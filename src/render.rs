//! Render structured IR in lexical scopes. A prototype with unstructured
//! edges shares upvalue cells with its surrounding lexical functions.
use crate::func::{Chunk, Constant, Layout};
use crate::ir::{global_name, Capture, Expr, Node, Stmt};
use crate::source::{fields, identifier, lua_literal, prototype, TextEncoding};
use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io::Write;

struct Render {
  layout: Layout,
  encoding: TextEncoding,
  globals: HashSet<String>,
  out: String,
  helpers: bool,
  env: bool,
  setlist: bool,
}
struct Scope {
  regs: Vec<String>,
  up: Vec<String>,
}
fn allocate(base: String, names: &mut HashSet<String>) -> String {
  if names.insert(base.clone()) {
    return base;
  }
  for n in 2.. {
    let s = format!("{base}_{n}");
    if names.insert(s.clone()) {
      return s;
    }
  }
  unreachable!()
}
fn id_for(parent: &str, i: usize) -> String {
  format!("{parent}.{i}")
}
impl Render {
  fn scope(&self, node: &Node, up: Vec<String>) -> Scope {
    let mut used = self.globals.clone();
    used.extend(up.iter().cloned());
    let f = node.f;
    let mut names: HashMap<usize, HashSet<&str>> = HashMap::new();
    let mut active = Vec::new();
    for (name, start, end) in &f.locals {
      active.retain(|to| to > start);
      if let Some(name) = identifier(name) {
        names.entry(active.len()).or_default().insert(name);
      }
      active.push(*end);
    }
    let mut inferred = HashMap::new();
    if let Some(body) = &node.body {
      infer_names(node, body, &mut inferred)
    }
    let regs = (0..f.signature[3] as usize)
      .map(|r| {
        let base = names
          .get(&r)
          .filter(|v| v.len() == 1)
          .and_then(|v| v.iter().next())
          .map(|s| s.to_string())
          .or_else(|| {
            inferred
              .get(&r)
              .cloned()
              .flatten()
              .filter(|_| r >= f.signature[1] as usize)
          })
          .unwrap_or_else(|| {
            if r < (f.signature[1] as usize) {
              format!("arg{}", r + 1)
            } else {
              format!("value{}", r + 1)
            }
          });
        let base = if crate::source::valid_identifier(&base) {
          base
        } else {
          format!("value{}", r + 1)
        };
        allocate(base, &mut used)
      })
      .collect();
    Scope { regs, up }
  }
  fn line(&mut self, indent: usize, s: &str) {
    self.out.push_str(&"  ".repeat(indent));
    self.out.push_str(s);
    self.out.push('\n')
  }
  fn global(&mut self, node: &Node, k: usize) -> Result<String> {
    if let Some(n) = global_name(node.f, k) {
      if !RESERVED.contains(&n) {
        return Ok(n.into());
      }
    }
    self.env = true;
    Ok(format!(
      "__lua_env(1)[{}]",
      lua_literal(
        node.f.constants.get(k).context("unknown global")?,
        self.layout,
        self.encoding
      )
    ))
  }
  fn binding(&self, s: &Scope, c: &Capture) -> Result<String> {
    Ok(
      match c {
        Capture::Local(i) => s.regs.get(*i),
        Capture::Up(i) => s.up.get(*i),
      }
      .context("invalid closure capture")?
      .clone(),
    )
  }
  fn closure(
    &mut self,
    child: &Node,
    s: &Scope,
    child_id: &str,
    bindings: &[Capture],
    indent: usize,
    name: Option<&str>,
  ) -> Result<String> {
    let up = bindings
      .iter()
      .map(|c| self.binding(s, c))
      .collect::<Result<Vec<_>>>()?;
    if child.body.is_none() {
      self.env = true;
      let cells = up
        .iter()
        .enumerate()
        .map(|(i, u)| {
          let get = format!("function() return {u} end");
          let set = format!("function(__captured) {u} = __captured end");
          format!("[{i}] = H.reference({get}, {set})")
        })
        .collect::<Vec<_>>()
        .join(", ");
      return Ok(format!(
        "H.closure(\"{child_id}\", {{{cells}}}, __lua_env(1))"
      ));
    }
    let scope = self.scope(child, up);
    let buffer = std::mem::take(&mut self.out);
    writeln!(
      self.out,
      "function{}({})",
      name.map(|n| format!(" {n}")).unwrap_or_default(),
      params(child, &scope)
    )?;
    self.body(child, &scope, child_id, indent + 1)?;
    write!(self.out, "{}end", "  ".repeat(indent))?;
    Ok(std::mem::replace(&mut self.out, buffer))
  }
  fn expr(&mut self, e: &Expr, n: &Node, s: &Scope, id: &str, level: usize) -> Result<String> {
    use Expr::*;
    let mut sub = |v: &Expr| self.expr(v, n, s, id, level);
    Ok(match e {
      Reg(r) => s.regs.get(*r).context("invalid IR register")?.clone(),
      Up(i) => s.up.get(*i).context("invalid IR upvalue")?.clone(),
      K(k) => lua_literal(
        n.f.constants.get(*k).context("invalid constant")?,
        self.layout,
        self.encoding,
      ),
      Global(k) => self.global(n, *k)?,
      Bool(v) => v.to_string(),
      Nil => "nil".into(),
      Varargs => "...".into(),
      Spread(v) => sub(v)?,
      Unary(op, v) => {
        let rhs = operand(v, sub(v)?, 7, false);
        let space = if *op == "not" || (*op == "-" && rhs.starts_with('-')) {
          " "
        } else {
          ""
        };
        format!("{op}{space}{rhs}")
      }
      Binary(op, l, r) => {
        let prec = precedence(e);
        let right_assoc = matches!(*op, ".." | "^");
        let left = operand(l, sub(l)?, prec, right_assoc || prec == 3);
        let right = operand(
          r,
          sub(r)?,
          prec,
          !right_assoc && !matches!(*op, "and" | "or"),
        );
        format!("{left} {op} {right}")
      }
      Field(t, k) => {
        let table = prefix(t, sub(t)?);
        if let Some(name) = key(n, k) {
          format!("{table}.{name}")
        } else {
          format!("{table}[{}]", sub(k)?)
        }
      }
      Call(f, args) => {
        let func = prefix(f, sub(f)?);
        format!(
          "{func}({})",
          self.values(args, n, s, id, level, false)?.join(", ")
        )
      }
      Method(obj, name, args) => {
        let obj = prefix(obj, sub(obj)?);
        format!(
          "{obj}:{name}({})",
          self.values(args, n, s, id, level, false)?.join(", ")
        )
      }
      Table(entries) => {
        let mut items = Vec::new();
        for (k, v) in entries {
          let key = match k {
            Some(k) => {
              if let Some(name) = key(n, k) {
                format!("{name} = ")
              } else {
                format!("[{}] = ", self.expr(k, n, s, id, level + 1)?)
              }
            }
            None => String::new(),
          };
          let mut vstr = self.expr(v, n, s, id, level + 1)?;
          if k.is_none() && matches!(v, Call(..) | Method(..) | Varargs) {
            vstr = format!("({vstr})")
          }
          items.push(format!("{key}{vstr}"));
        }
        if items.is_empty() {
          "{}".into()
        } else if items.iter().map(String::len).sum::<usize>() + items.len() * 2 < 85
          && !items.iter().any(|s| s.contains('\n'))
        {
          format!("{{ {} }}", items.join(", "))
        } else {
          let sep = format!(",\n{}", "  ".repeat(level + 1));
          format!(
            "{{\n{}{}\n{}}}",
            "  ".repeat(level + 1),
            items.join(&sep),
            "  ".repeat(level)
          )
        }
      }
      Closure(i, up) => self.closure(&n.children[*i], s, &id_for(id, *i), up, level, None)?,
    })
  }
  fn values(
    &mut self,
    v: &[Expr],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    multiple: bool,
  ) -> Result<Vec<String>> {
    v.iter()
      .enumerate()
      .map(|(i, e)| {
        let text = self.expr(e, n, s, id, level)?;
        Ok(
          if i + 1 == v.len()
            && !multiple
            && matches!(e, Expr::Call(..) | Expr::Method(..) | Expr::Varargs)
          {
            format!("({text})")
          } else {
            text
          },
        )
      })
      .collect()
  }
  fn body(&mut self, n: &Node, s: &Scope, id: &str, level: usize) -> Result<()> {
    let body = n.body.as_ref().context("missing structured body")?;
    let mut declared = (1u128 << n.f.signature[1]) - 1;
    for (index, stmt) in body.iter().enumerate() {
      let needed = used(stmt) & !declared;
      declared |= needed;
      let inline = if let Stmt::Set(lhs, rhs) = stmt {
        needed != 0
          && lhs.len() == needed.count_ones() as usize
          && lhs
            .iter()
            .all(|v| matches!(v,Expr::Reg(i) if needed&(1<<i)!=0))
          && rhs.iter().all(|v| v.reads() & needed == 0)
      } else {
        false
      };
      if needed != 0 && !inline {
        let vars = s
          .regs
          .iter()
          .enumerate()
          .filter(|(i, _)| needed & (1 << i) != 0)
          .map(|(_, v)| v.as_str())
          .collect::<Vec<_>>();
        self.line(level, &format!("local {}", vars.join(", ")));
      }
      if index + 1 == body.len() && matches!(stmt,Stmt::Return(v) if v.is_empty()) {
        break;
      }
      self.statement(stmt, n, s, id, level, inline)?;
    }
    Ok(())
  }
  fn block(&mut self, b: &[Stmt], n: &Node, s: &Scope, id: &str, level: usize) -> Result<()> {
    for stmt in b {
      self.statement(stmt, n, s, id, level, false)?
    }
    Ok(())
  }
  fn condition(&mut self, e: &Expr, n: &Node, s: &Scope, id: &str, d: usize) -> Result<String> {
    let Expr::Binary(op @ ("and" | "or"), _, _) = e else {
      return self.expr(e, n, s, id, d);
    };
    fn terms<'a>(e: &'a Expr, op: &str, out: &mut Vec<&'a Expr>) {
      if let Expr::Binary(inner, a, b) = e {
        if *inner == op {
          terms(a, op, out);
          terms(b, op, out);
          return;
        }
      }
      out.push(e);
    }
    let mut operands = Vec::new();
    terms(e, op, &mut operands);
    let parts = operands
      .into_iter()
      .map(|term| {
        Ok(operand(
          term,
          self.expr(term, n, s, id, d)?,
          precedence(e),
          false,
        ))
      })
      .collect::<Result<Vec<_>>>()?;
    let width =
      2 * d + 8 + parts.iter().map(String::len).sum::<usize>() + (parts.len() - 1) * (op.len() + 2);
    let separator = if width > 100 {
      format!("\n{}{op} ", "  ".repeat(d + 2))
    } else {
      format!(" {op} ")
    };
    Ok(parts.join(&separator))
  }
  fn statement(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &Scope,
    id: &str,
    d: usize,
    local: bool,
  ) -> Result<()> {
    use Expr::*;
    let text = match stmt {
      Stmt::Set(lhs, rhs) => {
        if let ([Global(k)], [Closure(i, up)]) = (&lhs[..], &rhs[..]) {
          if let Some(name) = global_name(n.f, *k).filter(|x| !RESERVED.contains(x)) {
            if n.children[*i].body.is_some() {
              let function =
                self.closure(&n.children[*i], s, &id_for(id, *i), up, d, Some(name))?;
              if !self.out.is_empty() && !self.out.ends_with("\n\n") {
                self.out.push('\n')
              }
              self.line(d, &function);
              return Ok(());
            }
          }
        }
        let lhs_text = self.values(lhs, n, s, id, d, true)?.join(", ");
        let rhs_text = self.values(rhs, n, s, id, d, true)?.join(", ");
        format!(
          "{}{lhs_text} = {rhs_text}",
          if local { "local " } else { "" }
        )
      }
      Stmt::Call(e) => self.expr(e, n, s, id, d)?,
      Stmt::Break => "break".into(),
      Stmt::Return(v) => {
        if v.is_empty() {
          "return".into()
        } else {
          format!("return {}", self.values(v, n, s, id, d, false)?.join(", "))
        }
      }
      Stmt::List(r, offset, v) => {
        self.setlist = true;
        let args = self.values(v, n, s, id, d, false)?.join(", ");
        format!("__lua_setlist({}, {offset}, {args})", s.regs[*r])
      }
      Stmt::If(cond, yes, no) => {
        let c = self.condition(cond, n, s, id, d)?;
        self.line(d, &format!("if {c} then"));
        self.block(yes, n, s, id, d + 1)?;
        let mut tail = no.as_slice();
        while let [Stmt::If(next, branch, rest)] = tail {
          let c = self.condition(next, n, s, id, d)?;
          self.line(d, &format!("elseif {c} then"));
          self.block(branch, n, s, id, d + 1)?;
          tail = rest;
        }
        if !tail.is_empty() {
          self.line(d, "else");
          self.block(tail, n, s, id, d + 1)?
        }
        "end".into()
      }
      Stmt::For(r, bounds, body) => {
        let mut vals = self.values(bounds, n, s, id, d, false)?;
        if vals.last().is_some_and(|x| x == "1") {
          vals.pop();
        }
        self.line(d, &format!("for {} = {} do", s.regs[*r], vals.join(", ")));
        self.block(body, n, s, id, d + 1)?;
        "end".into()
      }
      Stmt::Each(r, count, iter, body) => {
        let vars = s
          .regs
          .get(*r..r + count)
          .context("invalid iterator registers")?
          .join(", ");
        let vals = self.values(iter, n, s, id, d, true)?.join(", ");
        self.line(d, &format!("for {vars} in {vals} do"));
        self.block(body, n, s, id, d + 1)?;
        "end".into()
      }
      Stmt::Repeat(b, cond) => {
        self.line(d, "repeat");
        self.block(b, n, s, id, d + 1)?;
        format!("until {}", self.condition(cond, n, s, id, d)?)
      }
      Stmt::While(setup, cond, b) => {
        let c = self.condition(cond, n, s, id, d + usize::from(!setup.is_empty()))?;
        if setup.is_empty() {
          self.line(d, &format!("while {c} do"))
        } else {
          self.line(d, "while true do");
          self.block(setup, n, s, id, d + 1)?;
          self.line(d + 1, &format!("if not ({c}) then break end"))
        }
        self.block(b, n, s, id, d + 1)?;
        "end".into()
      }
    };
    if text.starts_with('(') {
      self.line(d, &format!("do {text} end"))
    } else {
      self.line(d, &text)
    }
    Ok(())
  }
  fn factories(&mut self, n: &Node, id: &str, parent_uses_blocks: bool) -> Result<()> {
    if n.body.is_none() {
      self.helpers = true;
      let mut bytes = Vec::new();
      prototype(
        n.f,
        id,
        "basic blocks",
        self.layout,
        self.encoding,
        &mut bytes,
      )?;
      self.out.push_str(std::str::from_utf8(&bytes)?);
    } else if parent_uses_blocks {
      let up = (0..n.f.signature[0])
        .map(|i| format!("__lua_up[{i}][1][__lua_up[{i}][2]]"))
        .collect();
      let scope = self.scope(n, up);
      self.line(0, &format!("functions[\"{id}\"] = function(__lua_up)"));
      self.line(1, &format!("return function({})", params(n, &scope)));
      self.body(n, &scope, id, 2)?;
      self.line(1, "end");
      self.line(0, "end");
    }
    for (i, child) in n.children.iter().enumerate() {
      self.factories(child, &id_for(id, i), n.body.is_none())?
    }
    Ok(())
  }
}
const RESERVED: &[&str] = &[
  "H",
  "functions",
  "__lua_env",
  "__lua_setlist",
  "__lua_up",
  "__captured",
  "__lua_main",
  "arg",
];
fn params(n: &Node, s: &Scope) -> String {
  let mut params = s.regs[..n.f.signature[1] as usize].to_vec();
  if n.f.signature[2] & 2 != 0 {
    params.push("...".into())
  }
  params.join(", ")
}
fn key<'a>(n: &'a Node, k: &Expr) -> Option<&'a str> {
  let Expr::K(i) = k else { return None };
  let Constant::String(s) = n.f.constants.get(*i)? else {
    return None;
  };
  identifier(s)
}
fn precedence(e: &Expr) -> u8 {
  match e {
    Expr::Binary(op, _, _) => match *op {
      "or" => 1,
      "and" => 2,
      "==" | "~=" | "<" | "<=" | ">" | ">=" => 3,
      ".." => 4,
      "+" | "-" => 5,
      "*" | "/" | "%" => 6,
      "^" => 8,
      _ => unreachable!(),
    },
    Expr::Unary(..) => 7,
    _ => 9,
  }
}
fn operand(e: &Expr, text: String, level: u8, group_equal: bool) -> String {
  let child = precedence(e);
  if child < level || (group_equal && child == level) {
    format!("({text})")
  } else {
    text
  }
}
// Use a getter or field as a hint only when every surviving assignment to
// this slot agrees. Reused VM slots otherwise keep a neutral name.
fn infer_names(n: &Node, body: &[Stmt], hints: &mut HashMap<usize, Option<String>>) {
  fn record(hints: &mut HashMap<usize, Option<String>>, r: usize, hint: Option<String>) {
    hints
      .entry(r)
      .and_modify(|old| {
        if *old != hint {
          *old = None
        }
      })
      .or_insert(hint);
  }
  for stmt in body {
    match stmt {
      Stmt::Set(to, v) => {
        for (i, lhs) in to.iter().enumerate() {
          if let Expr::Reg(r) = lhs {
            let hint = match v.get(i) {
              Some(Expr::Call(f, _)) => {
                if let Expr::Global(k) = **f {
                  global_name(n.f, k)
                    .and_then(|s| s.strip_prefix("Get"))
                    .filter(|s| s.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
                    .map(|s| format!("{}{}", s[..1].to_ascii_lowercase(), &s[1..]))
                } else {
                  None
                }
              }
              Some(Expr::Field(_, k)) => key(n, k).map(str::to_owned),
              _ => None,
            };
            record(hints, *r, hint);
          }
        }
      }
      Stmt::For(r, _, b) => {
        record(hints, *r, Some("index".into()));
        infer_names(n, b, hints)
      }
      Stmt::Each(_, _, _, b) | Stmt::Repeat(b, _) => infer_names(n, b, hints),
      Stmt::If(_, a, b) | Stmt::While(a, _, b) => {
        infer_names(n, a, hints);
        infer_names(n, b, hints)
      }
      _ => {}
    }
  }
}
fn prefix(e: &Expr, s: String) -> String {
  if matches!(
    e,
    Expr::Global(_)
      | Expr::Reg(_)
      | Expr::Up(_)
      | Expr::Call(..)
      | Expr::Method(..)
      | Expr::Field(..)
  ) {
    s
  } else {
    format!("({s})")
  }
}
fn used(s: &Stmt) -> u128 {
  let all = |v: &[Expr]| v.iter().fold(0, |m, v| m | v.reads());
  let block = |b: &[Stmt]| b.iter().fold(0, |m, s| m | used(s));
  match s {
    Stmt::Set(l, r) => all(l) | all(r),
    Stmt::Call(c) => c.reads(),
    Stmt::Return(v) => all(v),
    Stmt::Break => 0,
    Stmt::List(i, _, v) => (1 << i) | all(v),
    Stmt::If(c, a, b) => c.reads() | block(a) | block(b),
    Stmt::For(i, v, b) => all(v) | (block(b) & !(1 << i)),
    Stmt::Each(i, n, v, b) => all(v) | (block(b) & !(((1 << n) - 1) << i)),
    Stmt::While(a, c, b) => block(a) | c.reads() | block(b),
    Stmt::Repeat(b, c) => block(b) | c.reads(),
  }
}
pub fn write_chunk(c: &Chunk, out: &mut impl Write) -> Result<()> {
  fn collect(n: &Node, g: &mut HashSet<String>) {
    for w in &n.f.code {
      let (op, _, _, _, k) = fields(*w);
      if matches!(op, 5 | 7) {
        if let Some(name) = global_name(n.f, k) {
          g.insert(name.into());
        }
      }
    }
    for n in &n.children {
      collect(n, g)
    }
  }
  let root = Node::lift(&c.main);
  let mut globals = RESERVED.iter().map(|s| s.to_string()).collect();
  collect(&root, &mut globals);
  let mut r = Render {
    layout: c.layout,
    encoding: TextEncoding::infer(&c.main),
    globals,
    out: String::new(),
    helpers: false,
    env: false,
    setlist: false,
  };
  r.factories(&root, "0", false)?;
  let factories = std::mem::take(&mut r.out);
  if root.body.is_some() {
    let mut taken = r.globals.clone();
    let up = (0..root.f.signature[0])
      .map(|i| allocate(format!("upvalue{}", i + 1), &mut taken))
      .collect::<Vec<_>>();
    let scope = r.scope(&root, up.clone());
    if !up.is_empty() {
      r.line(0, &format!("local {}", up.join(", ")))
    }
    if r.helpers || root.f.signature[1] > 0 {
      r.line(
        0,
        &format!("local function __lua_main({})", params(&root, &scope)),
      );
      r.body(&root, &scope, "0", 1)?;
      r.line(0, "end");
      if !r.helpers {
        r.line(0, "return __lua_main(...)")
      }
    } else {
      r.body(&root, &scope, "0", 0)?;
    }
  } else {
    r.env = true;
    let cells = (0..root.f.signature[0])
      .map(|i| format!("[{i}] = {{{{}}, 1}}"))
      .collect::<Vec<_>>()
      .join(", ");
    r.line(
      0,
      &format!("return H.closure(\"0\", {{{cells}}}, __lua_env(1))(...)"),
    );
  }
  writeln!(out, "-- Reconstructed Lua 5.1 source.")?;
  if r.env || r.helpers {
    writeln!(out, "local __lua_env = getfenv")?
  }
  if r.setlist {
    out.write_all(
      br##"local __lua_setlist
do
  local rawset, select = rawset, select
  function __lua_setlist(t, offset, ...)
    for i = select("#", ...), 1, -1 do rawset(t, offset + i, (select(i, ...))) end
  end
end
"##,
    )?;
  }
  if r.helpers {
    writeln!(out, "local functions, H = {{}}, {{}}")?;
    if root.body.is_some() {
      out.write_all(r.out.as_bytes())?;
      r.out.clear();
      r.line(0, "return __lua_main(...)");
    }
    out.write_all(factories.as_bytes())?;
    // Isolate helper locals from package globals such as 'type' and 'unpack'.
    writeln!(out, "do")?;
    out.write_all(include_bytes!("source_runtime.lua"))?;
    writeln!(out, "end\n")?;
  }
  out.write_all(r.out.as_bytes())?;
  Ok(())
}
