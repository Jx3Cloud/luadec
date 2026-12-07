//! Emit the register-based Lua fallback from lifted bytecode blocks.
use super::{identifier, lua_literal, TextEncoding};
use crate::bytecode::{
  Arity, BlockInstruction, Capture, Exit, InstructionGraph, ListBatch, Operation, Values,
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

  fn operand(&self, operand: usize) -> Result<String> {
    Ok(if operand < 256 {
      format!("r[{operand}]")
    } else {
      self.constant(operand - 256)?.into()
    })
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

  fn field(&self, base: usize, key: usize) -> Result<String> {
    if let Some(Constant::String(s)) = key
      .checked_sub(256)
      .and_then(|k| self.function.constants.get(k))
    {
      if let Some(name) = identifier(s) {
        return Ok(format!("r[{base}].{name}"));
      }
    }
    Ok(format!("r[{base}][{}]", self.operand(key)?))
  }

  fn operation(&self, instruction: BlockInstruction<'_>) -> Result<String> {
    let id = self.id;
    let pc = instruction.pc;
    let (_, a, b, c, bx) = instruction.operands;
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
      Operation::Instruction(op) => match op {
        0 => format!("r[{a}] = r[{b}]"),
        1 => format!("r[{a}] = {}", self.constant(bx)?),
        2 => {
          let assign = format!("r[{a}] = {}", b != 0);
          if let Exit::Jump(target) = instruction.exit {
            format!("{assign}\n    return {target}")
          } else {
            assign
          }
        }
        3 => format!("for i = {a}, {b} do r[i] = nil end"),
        4 => format!("r[{a}] = H.get(s.up[{b}])"),
        5 => format!("r[{a}] = {}", self.global(bx)?),
        6 => format!("r[{a}] = {}", self.field(b, c)?),
        7 => format!("{} = r[{a}]", self.global(bx)?),
        8 => format!("H.set(s.up[{b}], r[{a}])"),
        9 => format!("{} = {}", self.field(a, b)?, self.operand(c)?),
        11 => format!("r[{}], r[{a}] = r[{b}], {}", a + 1, self.field(b, c)?),
        12..=17 => format!(
          "r[{a}] = {} {} {}",
          self.operand(b)?,
          ["+", "-", "*", "/", "%", "^"][op - 12],
          self.operand(c)?
        ),
        18..=20 => format!("r[{a}] = {}r[{b}]", ["-", "not ", "#"][op - 18]),
        21 => format!(
          "r[{a}] = {}",
          (b..=c)
            .map(|i| format!("r[{i}]"))
            .collect::<Vec<_>>()
            .join(" .. ")
        ),
        22 | 32 => {
          let target = dest()?;
          if op == 22 {
            format!("return {target}")
          } else {
            format!("for i = {a}, {} do r[i] = H.assert(H.tonumber(r[i]), \"numeric for operand\") end\n    r[{a}] = r[{a}] - r[{}]\n    return {target}",a+2,a+2)
          }
        }
        23..=25 => {
          let pred = format!(
            "{} {} {}",
            self.operand(b)?,
            ["==", "<", "<="][op - 23],
            self.operand(c)?
          );
          let (taken, skipped) = branch()?;
          let (yes, no) = if a == 0 {
            (skipped, taken)
          } else {
            (taken, skipped)
          };
          choose(pred, yes, no)
        }
        26 => {
          let pred = format!("{}r[{a}]", if c == 0 { "not " } else { "" });
          let (taken, skipped) = branch()?;
          choose(pred, taken, skipped)
        }
        31 => {
          format!("local step = r[{}]\n    local index = r[{a}] + step\n    if (step > 0 and index <= r[{}]) or (step <= 0 and index >= r[{}]) then\n      r[{a}], r[{}] = index, index\n      return {}\n    end\n    return {}",a+2,a+1,a+1,a+3,dest()?,branch()?.1)
        }
        33 => {
          let (taken, skipped) = branch()?;
          format!("H.results(s, {}, {c}, r[{a}](r[{}], r[{}]))\n    if r[{}] ~= nil then r[{}] = r[{}] return {} end\n    return {}",a+3,a+1,a+2,a+3,a+2,a+3,taken,skipped)
        }
        _ => bail!("unknown instruction at {id}:{pc}"),
      },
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
  encoding: TextEncoding,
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
