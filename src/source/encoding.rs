use crate::func::{Constant, Function};
use crate::listing::quoted_text;
use anyhow::{Context, Result};
use clap::ValueEnum;
use std::borrow::Cow;
use std::io::Write;

/// The encoding used to interpret existing Lua string bytes for display.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
pub enum StringEncoding {
  #[default]
  Auto,
  #[value(name = "utf-8", alias = "utf8")]
  Utf8,
  Gb18030,
}

/// The encoding of the reconstructed Lua source file.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
pub enum OutputEncoding {
  #[default]
  #[value(name = "utf-8", alias = "utf8")]
  Utf8,
  Gb18030,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct EncodingOptions {
  pub strings: StringEncoding,
  pub output: OutputEncoding,
}

impl OutputEncoding {
  fn decode(self, bytes: &[u8]) -> Option<Cow<'_, str>> {
    match self {
      Self::Utf8 => std::str::from_utf8(bytes).ok().map(Cow::Borrowed),
      Self::Gb18030 => {
        encoding_rs::GB18030.decode_without_bom_handling_and_without_replacement(bytes)
      }
    }
    .filter(|s| readable_text(s))
  }

  fn encode(self, text: &str) -> Option<Cow<'_, [u8]>> {
    match self {
      Self::Utf8 => Some(Cow::Borrowed(text.as_bytes())),
      Self::Gb18030 => {
        let (bytes, _, replaced) = encoding_rs::GB18030.encode(text);
        (!replaced).then_some(bytes)
      }
    }
  }

  pub(crate) fn write(self, out: &mut impl Write, text: &str) -> Result<()> {
    let bytes = self
      .encode(text)
      .context("encode reconstructed Lua source")?;
    Ok(out.write_all(&bytes)?)
  }

  fn other(self) -> Self {
    match self {
      Self::Utf8 => Self::Gb18030,
      Self::Gb18030 => Self::Utf8,
    }
  }
}

fn readable_text(text: &str) -> bool {
  text
    .chars()
    .all(|c| !c.is_control() || matches!(c, '\t' | '\n' | '\r'))
}

/// A valid Unicode filename can also represent legacy bytes read as UTF-8.
/// Callers should use this spelling only when a real file or index entry matches it.
pub fn legacy_path_alternative(path: &str) -> Option<Cow<'_, str>> {
  if path.is_ascii() {
    return None;
  }
  OutputEncoding::Gb18030
    .decode(path.as_bytes())
    .filter(|legacy| legacy != path)
}

// Only unambiguous printable strings vote on the interpretation of ambiguous ones.
fn infer(f: &Function) -> OutputEncoding {
  fn count(f: &Function, utf8: &mut usize, gb18030: &mut usize) {
    for k in &f.constants {
      let Constant::String(raw) = k else { continue };
      let bytes = raw.strip_suffix(&[0]).unwrap_or(raw);
      if bytes.is_ascii() {
        continue;
      }
      match (
        OutputEncoding::Utf8.decode(bytes).is_some(),
        OutputEncoding::Gb18030.decode(bytes).is_some(),
      ) {
        (true, false) => *utf8 += 1,
        (false, true) => *gb18030 += 1,
        _ => {}
      }
    }
    for child in &f.children {
      count(child, utf8, gb18030);
    }
  }
  let (mut utf8, mut gb18030) = (0, 0);
  count(f, &mut utf8, &mut gb18030);
  if gb18030 > utf8 {
    OutputEncoding::Gb18030
  } else {
    OutputEncoding::Utf8
  }
}

#[derive(Clone, Copy)]
pub(crate) struct LiteralEncoding {
  preferred: OutputEncoding,
  allow_fallback: bool,
  pub output: OutputEncoding,
}

impl LiteralEncoding {
  pub fn new(f: &Function, options: EncodingOptions) -> Self {
    Self {
      preferred: match options.strings {
        StringEncoding::Auto => infer(f),
        StringEncoding::Utf8 => OutputEncoding::Utf8,
        StringEncoding::Gb18030 => OutputEncoding::Gb18030,
      },
      allow_fallback: options.strings == StringEncoding::Auto,
      output: options.output,
    }
  }

  pub(super) fn string_literal(self, bytes: &[u8], escaped: String) -> String {
    if bytes.is_ascii() {
      return escaped;
    }
    let mut encoding = self.preferred;
    let mut decoded = encoding.decode(bytes);
    if decoded.is_none() && self.allow_fallback {
      encoding = encoding.other();
      decoded = encoding.decode(bytes);
    }
    let Some(text) = decoded else {
      return escaped;
    };
    if encoding == self.output && (encoding == OutputEncoding::Utf8 || safe_gb18030(bytes, &text)) {
      return quoted_text(&text);
    }
    let hint = text
      .replace('\t', r"\t")
      .replace('\r', r"\r")
      .replace('\n', r"\n");
    let Some(hint_bytes) = self.output.encode(&hint) else {
      return escaped;
    };
    let mut sep = "=".to_owned();
    // Scan the emitted bytes because a GB18030 trail byte can be ']'.
    // A partial delimiter at the end can also borrow the next ']'.
    loop {
      let end = format!("]{sep}]");
      if !hint_bytes.windows(end.len()).any(|s| s == end.as_bytes())
        && !hint_bytes.ends_with(&end.as_bytes()[..end.len() - 1])
      {
        break;
      }
      sep.push('=');
    }
    format!("{escaped} --[{sep}[{hint}]{sep}] ")
  }
}

fn safe_gb18030(bytes: &[u8], text: &str) -> bool {
  // Lua can escape a standalone backslash, but it also sees a trail byte
  // of 0x5c as a backslash. Quote that sequence using decimal byte escapes.
  let backslashes = |s: &[u8]| s.iter().filter(|&&byte| byte == b'\\').count();
  backslashes(bytes) == backslashes(text.as_bytes())
    && OutputEncoding::Gb18030
      .encode(text)
      .is_some_and(|encoded| encoded == bytes)
}
