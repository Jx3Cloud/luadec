pub(super) struct Family {
  pub name: &'static str,
  pub cases: Vec<(String, String)>,
}

pub(super) fn families() -> [Family; 6] {
  [
    Family {
      name: "Capture lifetimes",
      cases: captures(),
    },
    Family {
      name: "Short-circuit results",
      cases: choices(),
    },
    Family {
      name: "Shared exits",
      cases: exits(),
    },
    Family {
      name: "Call operands",
      cases: calls(),
    },
    Family {
      name: "Constructor ownership",
      cases: constructors(),
    },
    Family {
      name: "Reference ordering",
      cases: references(),
    },
  ]
}

fn captures() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for (scope, head) in [
    ("block", "do"),
    ("branch", "if active then"),
    ("iteration", "for index = 1, 2 do"),
  ] {
    for (update, write) in [
      ("direct", "value = value + 5"),
      (
        "branch",
        "if active then value = value + 5 else value = value + 6 end",
      ),
      ("call", "value = Mark('replacement', value + 7)"),
    ] {
      for (publish, remember) in [
        ("always", "Remember('read', function() return value end)"),
        (
          "conditional",
          "if choice then Remember('read', function() return value end) end",
        ),
      ] {
        let source = format!(
          r#"
            function Probe(state, active, choice, ...)
              {head}
                local value = Mark('initial', 2)
                {remember}
                {write}
                Remember('write', function() value = value + 1 return value end)
                Remember('reread', function() return value end)
              end
              do
                local value = Mark('reuse', 20)
                Remember('reuse', function() return value end)
              end
              return state.value
            end
          "#,
        );
        cases.push((format!("capture/{scope}/{update}/{publish}"), source));
      }
    }
  }
  cases
}

fn choices() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for (choice, value) in [
    ("and", "choice and Mark('right', 7)"),
    ("or", "choice or Mark('fallback', false)"),
    (
      "nil-fallback",
      "choice and Mark('right', nil) or Mark('fallback', 9)",
    ),
    (
      "false-fallback",
      "(choice and Mark('right', false)) or Mark('fallback', nil)",
    ),
    ("negation", "not choice and Mark('right', 7)"),
    ("call-result", "choice and Produce('right')"),
  ] {
    for (consumer, body) in [
      ("local", format!("local result = {value}\nreturn result")),
      (
        "store",
        format!("state[Mark('key', 'result')] = {value}\nreturn state.result"),
      ),
      ("argument", format!("return Collect({value})")),
      ("list", format!("return {{ {value}, 'tail' }}")),
    ] {
      cases.push((format!("choice/{choice}/{consumer}"), probe(&body)));
    }
  }
  cases
}

fn exits() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for (loop_kind, head, tail) in [
    ("while", "while step < 3 do", "end"),
    ("repeat", "repeat", "until step >= 3"),
    ("for", "for index = 1, 3 do", "end"),
  ] {
    for (exit, guard) in [
      (
        "compound",
        "if (active and step == 1) or step == 3 then break end",
      ),
      (
        "nested",
        "if active then if step == 2 then break end elseif step == 3 then break end",
      ),
      (
        "return",
        "if active and step == 1 then break elseif step == 2 then return Mark('early', step) end",
      ),
      (
        "effectful",
        "if active and Mark('guard', step) == 2 then break end",
      ),
    ] {
      let body = format!(
        "local step = 0\n{head}\nstep = step + 1\n{guard}\nMark('body', step)\n{tail}\nreturn Mark('join', step)"
      );
      cases.push((format!("exit/{loop_kind}/{exit}"), probe(&body)));
    }
  }
  cases
}

fn calls() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for (callee, target) in [
    ("ordinary", "Collect"),
    ("method", "state:method"),
    ("field-method", "state.receiver:method"),
  ] {
    for (arity, args) in [
      ("open-call", "Produce('argument')"),
      ("closed-call", "(Produce('argument'))"),
      ("open-vararg", "..."),
      ("closed-vararg", "(...)"),
      ("nonfinal-call", "Produce('first'), ..."),
      (
        "branched-argument",
        "choice and Mark('chosen', 12) or Mark('fallback', nil), Produce('tail')",
      ),
    ] {
      cases.push((
        format!("call/{callee}/{arity}"),
        probe(&format!("return {target}({args})")),
      ));
    }
  }
  cases
}

fn constructors() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for count in [2, 49, 50, 51, 101] {
    for form in ["list", "mixed"] {
      let mut fields = Vec::new();
      for number in 1..=count {
        let value = if number == 1 || number == count || number % 17 == 0 {
          format!("Mark('element', {number})")
        } else {
          number.to_string()
        };
        fields.push(value);
        if form == "mixed" && number == count.min(49) {
          fields.push("[Mark('key', 'label')] = Mark('field', 23)".to_owned());
        }
      }
      if form == "mixed" {
        fields.push("label = Mark('field again', 31)".to_owned());
      }
      for (publish, observation) in [
        ("return", ""),
        ("capture", "Remember('table', function() return record end)"),
      ] {
        let body = format!(
          "local record = {{\n{}\n}}\n{observation}\nreturn record",
          fields.join(",\n")
        );
        cases.push((
          format!("constructor/{count}/{form}/{publish}"),
          probe(&body),
        ));
      }
    }
  }
  cases
}

fn references() -> Vec<(String, String)> {
  let mut cases = Vec::new();
  for (destination, target, observe) in [
    ("field", "state.result", ""),
    ("global", "PublishedPatternResult", ""),
    (
      "upvalue",
      "saved",
      "Remember('saved', function() return saved end)",
    ),
  ] {
    for (order, first) in [
      ("fresh", "local seen"),
      ("seen", "local seen = state.result\nMark('seen', seen)"),
    ] {
      for shape in ["staged", "direct"] {
        let assignment = if shape == "staged" {
          format!("local temporary = Mark('operand', 7)\n{target} = temporary")
        } else {
          format!("{target} = Mark('operand', 7)")
        };
        let source = format!(
          "local saved = false\n{}",
          probe(&format!(
            "{first}\n{assignment}\n{observe}\nreturn {target}, seen"
          ))
        );
        cases.push((format!("reference/{destination}/{order}/{shape}"), source));
      }
    }
  }
  cases
}

fn probe(body: &str) -> String {
  format!("function Probe(state, active, choice, ...)\n{body}\nend\n")
}
