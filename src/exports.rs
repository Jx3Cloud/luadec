//! Discover names published by Lua 5.1 modules that copy a table into _G.
//! Names are lookup candidates. Executing the module in the target VM
//! supplies the values, including computed constants and metatables.
use crate::func::Function;
use crate::ir::{global_name, Expr, Node, Stmt};
use crate::source::OptimizationLevel;
use std::collections::{BTreeSet, HashMap};

fn literal_key<'a>(f: &'a Function, expr: &Expr) -> Option<&'a str> {
  match expr {
    Expr::K(k) => global_name(f, *k),
    _ => None,
  }
}

fn pairs_table<'a>(f: &Function, iter: &'a [Expr]) -> Option<&'a Expr> {
  let [Expr::Spread(call)] = iter else {
    return None;
  };
  let Expr::Call(func, args, _) = call.as_ref() else {
    return None;
  };
  let [table] = args.as_slice() else {
    return None;
  };
  matches!(func.as_ref(), Expr::Global(k) if global_name(f, *k) == Some("pairs")).then_some(table)
}

fn writes_global_key(f: &Function, body: &[Stmt], key: usize) -> bool {
  body.iter().any(|stmt| match stmt {
    Stmt::Set(to, _) => to.iter().any(|v| {
      matches!(v, Expr::Field(t, k)
      if matches!(t.as_ref(), Expr::Global(i) if global_name(f,*i)==Some("_G"))
        && matches!(k.as_ref(), Expr::Reg(r) | Expr::RetainedLocal(r) if *r==key))
    }),
    Stmt::Locals(_, b, ..) => writes_global_key(f, b, key),
    Stmt::If(_, a, b) => writes_global_key(f, a, key) || writes_global_key(f, b, key),
    _ => false,
  })
}

#[derive(Default)]
struct Record {
  keys: BTreeSet<String>,
  nested: HashMap<String, BTreeSet<String>>,
}

impl Record {
  fn from_table(f: &Function, fields: &[(Option<Expr>, Expr)]) -> Self {
    let mut record = Self::default();
    for (key, value) in fields {
      let Some(key) = key.as_ref().and_then(|k| literal_key(f, k)) else {
        continue;
      };
      record.keys.insert(key.into());
      if let Expr::Table { fields, .. } = value {
        let nested = fields
          .iter()
          .filter_map(|(k, _)| literal_key(f, k.as_ref()?).map(str::to_owned))
          .collect();
        record.nested.insert(key.into(), nested);
      }
    }
    record
  }
}

// Match writes of the form record["PREFIX_" .. key] in a loop over
// record.subtable. The prefix and the subtable's fields come from the chunk.
fn alias_prefix<'a>(f: &'a Function, dst: &Expr, record: usize, key: usize) -> Option<&'a str> {
  let Expr::Field(table, subscript) = dst else {
    return None;
  };
  let Expr::Binary("..", prefix, suffix, _) = subscript.as_ref() else {
    return None;
  };
  if matches!(table.as_ref(), Expr::Reg(r) | Expr::RetainedLocal(r) if *r == record)
    && matches!(suffix.as_ref(), Expr::Reg(r) | Expr::RetainedLocal(r) if *r == key)
  {
    literal_key(f, prefix)
  } else {
    None
  }
}

/// Identify record keys and module globals copied to _G by top-level pairs
/// loops. Private nested constants and callback assignments stay private.
pub fn published_names(f: &Function, module: &str) -> BTreeSet<String> {
  let mut public = BTreeSet::new();
  let Some(body) = Node::lift(f, OptimizationLevel::Roundtrip).body else {
    return public;
  };
  let mut records = HashMap::new();
  let mut globals = BTreeSet::new();
  for stmt in &body {
    match stmt {
      Stmt::Set(to, from) => {
        for (i, dst) in to.iter().enumerate() {
          match dst {
            Expr::Reg(r) => {
              records.remove(r);
              if let Some(Expr::Table { fields, .. }) = from.get(i) {
                records.insert(*r, Record::from_table(f, fields));
              }
            }
            Expr::Global(k) => globals.extend(global_name(f, *k).map(str::to_owned)),
            _ => {}
          }
        }
      }
      Stmt::Each(key, _, iter, body, _) => match pairs_table(f, iter) {
        Some(Expr::Table { fields, .. }) if writes_global_key(f, body, *key) => {
          public.extend(Record::from_table(f, fields).keys);
        }
        Some(Expr::Reg(r) | Expr::RetainedLocal(r)) if writes_global_key(f, body, *key) => {
          if let Some(record) = records.get(r) {
            public.extend(record.keys.iter().cloned());
          }
        }
        Some(Expr::Global(k))
          if global_name(f, *k) == Some(module) && writes_global_key(f, body, *key) =>
        {
          public.extend(globals.iter().cloned());
        }
        Some(Expr::Field(table, field)) => {
          let (Expr::Reg(r) | Expr::RetainedLocal(r)) = table.as_ref() else {
            continue;
          };
          let Some(record) = records.get_mut(r) else {
            continue;
          };
          let Some(keys) = literal_key(f, field).and_then(|k| record.nested.get(k)) else {
            continue;
          };
          for stmt in body {
            let Stmt::Set(to, _) = stmt else { continue };
            for prefix in to.iter().filter_map(|dst| alias_prefix(f, dst, *r, *key)) {
              record
                .keys
                .extend(keys.iter().map(|k| format!("{prefix}{k}")));
            }
          }
        }
        _ => {}
      },
      _ => {}
    }
  }
  public
}
