//! Emit the register-based Lua fallback from lifted bytecode blocks.
use super::{identifier, lua_literal, LiteralEncoding};
use crate::bytecode::{
  Arity, BlockInstruction, Capture, Exit, InstructionGraph, ListBatch, Operand, Operation,
  RegisterValue, Store, Test, Unary, Values,
};
use crate::func::{Constant, Function, Layout};
use crate::listing::quoted;
use anyhow::{bail, ensure, Context, Result};
use std::io::Write;

fn last_value(values: Values) -> String {
  match values.count {
    Arity::Open => "s.top-1".into(),
    Arity::Fixed(count) => (values.first as i64 + count as i64 - 1).to_string(),
  }
}

fn result_count(count: Arity) -> i64 {
  match count {
    Arity::Open => -1,
    Arity::Fixed(count) => count as i64,
  }
}

fn call_arguments(values: Values) -> String {
  let first = values.first;
  match values.count {
    Arity::Fixed(count) if count <= 63 => (first..first + count)
      .map(|slot| format!("r[{slot}]"))
      .collect::<Vec<_>>()
      .join(", "),
    _ => format!("H.unpack(r, {first}, {})", last_value(values)),
  }
}

struct BlockRenderer<'a> {
  function: &'a Function,
  id: &'a str,
  constants: Vec<String>,
}

impl BlockRenderer<'_> {
  fn constant(&self, index: usize) -> Result<&str> {
    self
      .constants
      .get(index)
      .map(String::as_str)
      .with_context(|| format!("unknown constant K{index} in {}", self.id))
  }

  fn operand(&self, operand: Operand) -> Result<String> {
    match operand {
      Operand::Register(register) => Ok(format!("r[{register}]")),
      Operand::Constant(index) => Ok(self.constant(index)?.into()),
    }
  }

  fn global(&self, i: usize) -> Result<String> {
    let Some(Constant::String(s)) = self.function.constants.get(i) else {
      bail!("expected string global K{i} in {}", self.id)
    };
    // A Lua module may replace the current environment partway through a block.
    // Emit real global accesses, qualifying names that would shadow generated locals.
    Ok(match identifier(s) {
      Some(name)
        if ![
          "r",
          "s",
          "H",
          "functions",
          "code",
          "step",
          "index",
          "i",
          "__lua_env",
          "__lua_main",
          "__lua_setlist",
        ]
        .contains(&name) =>
      {
        name.to_owned()
      }
      _ => format!("H.env(1)[{}]", quoted(s)),
    })
  }

  fn field(&self, base: usize, key: Operand) -> Result<String> {
    if let Operand::Constant(index) = key {
      if let Some(Constant::String(name)) = self.function.constants.get(index) {
        if let Some(name) = identifier(name) {
          return Ok(format!("r[{base}].{name}"));
        }
      }
    }
    Ok(format!("r[{base}][{}]", self.operand(key)?))
  }

  fn register_value(&self, value: RegisterValue) -> Result<String> {
    Ok(match value {
      RegisterValue::Copy(source) => format!("r[{source}]"),
      RegisterValue::Constant(index) => self.constant(index)?.into(),
      RegisterValue::Boolean(value) => value.to_string(),
      RegisterValue::Upvalue(index) => format!("H.get(s.up[{index}])"),
      RegisterValue::Global(index) => self.global(index)?,
      RegisterValue::Field { table, key } => self.field(table, key)?,
      RegisterValue::Arithmetic {
        operator,
        left,
        right,
      } => format!(
        "{} {} {}",
        self.operand(left)?,
        operator.symbol(),
        self.operand(right)?
      ),
      RegisterValue::Unary { operator, register } => {
        let prefix = match operator {
          Unary::Minus => "-",
          Unary::Not => "not ",
          Unary::Length => "#",
        };
        format!("{prefix}r[{register}]")
      }
      RegisterValue::Concat { first, last } => (first..=last)
        .map(|register| format!("r[{register}]"))
        .collect::<Vec<_>>()
        .join(" .. "),
    })
  }

  fn store(&self, store: Store) -> Result<String> {
    Ok(match store {
      Store::Global { name, source } => format!("{} = r[{source}]", self.global(name)?),
      Store::Upvalue { index, source } => format!("H.set(s.up[{index}], r[{source}])"),
      Store::Field { table, key, value } => {
        format!("{} = {}", self.field(table, key)?, self.operand(value)?)
      }
    })
  }

  fn operation(&self, instruction: BlockInstruction<'_>) -> Result<String> {
    let id = self.id;
    let pc = instruction.pc;
    let dest = || {
      instruction
        .exit
        .jump()
        .filter(|&target| target < self.function.code.len())
        .with_context(|| format!("invalid jump at {id}:{pc}"))
    };
    let branch = || {
      instruction
        .exit
        .branch()
        .with_context(|| format!("invalid branch at {id}:{pc}"))
    };
    let choose = |pred: String, yes: usize, no: usize| {
      format!("if {pred} then return {yes} else return {no} end")
    };
    Ok(match instruction.operation {
      Operation::Load { destination, value } => {
        let assign = format!("r[{destination}] = {}", self.register_value(value)?);
        match instruction.exit {
          Exit::Jump(target) => format!("{assign}\n    return {target}"),
          _ => assign,
        }
      }
      Operation::Clear { first, last } => format!("for i = {first}, {last} do r[i] = nil end"),
      Operation::Store(store) => self.store(store)?,
      Operation::Method {
        destination,
        receiver,
        key,
      } => {
        let method = self.field(receiver, key)?;
        format!(
          "r[{}], r[{destination}] = r[{receiver}], {method}",
          destination + 1
        )
      }
      Operation::Jump => format!("return {}", dest()?),
      Operation::Test(test) => {
        let (taken, skipped) = branch()?;
        match test {
          Test::Compare {
            operator,
            left,
            right,
            sense,
          } => {
            let pred = format!(
              "{} {} {}",
              self.operand(left)?,
              operator.symbol(),
              self.operand(right)?
            );
            let (yes, no) = if sense == 0 {
              (skipped, taken)
            } else {
              (taken, skipped)
            };
            choose(pred, yes, no)
          }
          Test::Truth {
            register,
            jump_on_truthy,
          } => {
            let prefix = if jump_on_truthy { "" } else { "not " };
            choose(format!("{prefix}r[{register}]"), taken, skipped)
          }
        }
      }
      Operation::ForPrepare(base) => {
        let step = base + 2;
        let target = dest()?;
        format!("for i = {base}, {step} do r[i] = H.assert(H.tonumber(r[i]), \"numeric for operand\") end\n    r[{base}] = r[{base}] - r[{step}]\n    return {target}")
      }
      Operation::ForStep(base) => {
        let limit = base + 1;
        let step = base + 2;
        let variable = base + 3;
        let taken = dest()?;
        let (_, skipped) = branch()?;
        format!("local step = r[{step}]\n    local index = r[{base}] + step\n    if (step > 0 and index <= r[{limit}]) or (step <= 0 and index >= r[{limit}]) then\n      r[{base}], r[{variable}] = index, index\n      return {taken}\n    end\n    return {skipped}")
      }
      Operation::IteratorStep { base, results } => {
        let state = base + 1;
        let control = base + 2;
        let first = base + 3;
        let (taken, skipped) = branch()?;
        format!("H.results(s, {first}, {results}, r[{base}](r[{state}], r[{control}]))\n    if r[{first}] ~= nil then r[{control}] = r[{first}] return {taken} end\n    return {skipped}")
      }
      Operation::NewTable { target, .. } => format!("r[{target}] = {{}}"),
      Operation::TestSet(test) => {
        let (taken, skipped) = branch()?;
        let copy = format!("r[{}] = r[{}]", test.copy.destination, test.copy.source);
        if let Some(truthy) = test.jump_on_truthy() {
          let pred = format!(
            "{}r[{}]",
            if truthy { "" } else { "not " },
            test.copy.source
          );
          format!("if {pred} then {copy} return {taken} else return {skipped} end")
        } else {
          format!("{copy}\n    return {taken}")
        }
      }
      Operation::Call {
        callee,
        arguments,
        results,
      } => {
        let call = format!("r[{callee}]({})", call_arguments(arguments));
        match results {
          Arity::Fixed(0) => call,
          Arity::Fixed(1) => format!("r[{callee}] = {call}"),
          _ => format!("H.results(s, {callee}, {}, {call})", result_count(results)),
        }
      }
      Operation::TailCall { callee, arguments } => {
        format!(
          "return nil, r[{callee}], H.pack({}), true",
          call_arguments(arguments)
        )
      }
      Operation::Return(values) => {
        let last = last_value(values);
        format!(
          "return nil, nil, H.pack(H.unpack(r, {}, {last}))",
          values.first
        )
      }
      Operation::List(ListBatch {
        table,
        block,
        values,
      }) => {
        let count = match values.count {
          Arity::Open => 0,
          Arity::Fixed(count) => count,
        };
        format!("H.list(s, {table}, {count}, {block})")
      }
      Operation::Close(first) => format!("H.close(s, {first})"),
      Operation::Closure {
        target,
        prototype,
        bindings,
      } => {
        let mut cells = Vec::new();
        for (index, binding) in bindings.iter().enumerate() {
          let cell = match binding.map_err(|error| anyhow::anyhow!("{error} at {id}:{pc}"))? {
            Capture::Local(slot) => format!("H.capture(s, {slot})"),
            Capture::Up(slot) => format!("s.up[{slot}]"),
          };
          cells.push(format!("[{index}]={cell}"));
        }
        format!(
          "r[{target}] = H.closure(\"{id}.{prototype}\", {{{}}}, H.env(1))",
          cells.join(", ")
        )
      }
      Operation::Vararg(values) => format!(
        "H.results(s, {}, {}, H.unpack(s.varargs, 1, s.varargs.n))",
        values.first,
        result_count(values.count)
      ),
    })
  }

  fn write_block(
    &self,
    graph: &InstructionGraph<'_>,
    start: usize,
    end: usize,
    out: &mut impl Write,
  ) -> Result<()> {
    ensure!(end <= self.function.code.len(), "branch outside prototype");
    writeln!(out, "  code[{start}] = function(s)\n    local r = s.r")?;
    let mut exit = Exit::Next;
    for instruction in graph.lift_block(start..end) {
      let instruction = instruction
        .map_err(|error| anyhow::anyhow!("{error} in {} starting at {start}", self.id))?;
      exit = instruction.exit;
      writeln!(out, "    {}", self.operation(instruction)?)?;
    }
    if exit == Exit::Next {
      writeln!(out, "    return {end}")?;
    }
    writeln!(out, "  end")?;
    Ok(())
  }
}

pub(crate) fn prototype(
  f: &Function,
  id: &str,
  label: &str,
  layout: Layout,
  encoding: LiteralEncoding,
  out: &mut impl Write,
) -> Result<()> {
  writeln!(
    out,
    "\n-- {label} (prototype {id}, lines {}..{})",
    f.first_line, f.last_line
  )?;
  writeln!(
    out,
    "functions[\"{id}\"] = function()\n  local code = {{params={}, legacy_arg={}}}",
    f.signature[1],
    f.signature[2] & 4 != 0
  )?;
  let renderer = BlockRenderer {
    function: f,
    id,
    constants: f
      .constants
      .iter()
      .map(|k| lua_literal(k, layout, encoding))
      .collect(),
  };
  let graph = InstructionGraph::new(f);
  let mut starts = graph.block_boundaries();
  // Keep long straight-line runs within Lua's compiler jump limits.
  let mut last_boundary = 0;
  for (pc, _) in graph.iter() {
    if pc - last_boundary >= 128 {
      starts.insert(pc);
      last_boundary = pc;
    }
  }
  let boundaries: Vec<_> = starts.into_iter().collect();
  for range in boundaries.windows(2) {
    let (start, end) = (range[0], range[1]);
    renderer.write_block(&graph, start, end, out)?;
  }
  writeln!(out, "  return code\nend")?;
  Ok(())
}
