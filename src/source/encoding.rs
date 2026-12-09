use crate::func::{Constant, Function};
use crate::listing::{matches_quoted_bytes, quoted_text};
use anyhow::{ensure, Context, Result};
use encoding_rs::{Encoding, GB18030, UTF_8};
use std::borrow::Cow;
use std::io::Write;
use std::str::FromStr;

/// The encoding used to interpret existing Lua string bytes for display.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum StringEncoding {
  #[default]
  Auto,
  Utf8,
  Gb18030,
  Named(&'static Encoding),
}

impl FromStr for StringEncoding {
  type Err = anyhow::Error;

  fn from_str(label: &str) -> Result<Self> {
    if label.eq_ignore_ascii_case("auto") {
      return Ok(Self::Auto);
    }
    let codec = lookup(label)?;
    Ok(if codec == UTF_8 {
      Self::Utf8
    } else if codec == GB18030 {
      Self::Gb18030
    } else {
      Self::Named(codec)
    })
  }
}

/// The encoding of the reconstructed Lua source file.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutputEncoding(&'static Encoding);

impl Default for OutputEncoding {
  fn default() -> Self {
    Self::Utf8
  }
}

impl FromStr for OutputEncoding {
  type Err = anyhow::Error;

  fn from_str(label: &str) -> Result<Self> {
    let codec = lookup(label)?;
    ensure!(
      codec.is_ascii_compatible(),
      "{} cannot encode Lua source because it is not ASCII-compatible",
      codec.name()
    );
    Ok(Self(codec))
  }
}

fn lookup(label: &str) -> Result<&'static Encoding> {
  Encoding::for_label_no_replacement(label.as_bytes())
    .with_context(|| format!("unknown or unsupported encoding {label:?}"))
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct EncodingOptions {
  pub strings: StringEncoding,
  pub output: OutputEncoding,
}

impl OutputEncoding {
  #[allow(non_upper_case_globals)]
  pub const Utf8: Self = Self(UTF_8);
  #[allow(non_upper_case_globals)]
  pub const Gb18030: Self = Self(GB18030);

  fn encode(self, text: &str) -> Option<Cow<'_, [u8]>> {
    let (bytes, _, replaced) = self.0.encode(text);
    (!replaced).then_some(bytes)
  }

  fn quote(self, text: &str, bytes: &[u8]) -> Option<String> {
    if self == Self::Utf8 {
      return (text.as_bytes() == bytes).then(|| quoted_text(text));
    }
    let literal = quoted_text(text);
    self
      .encode(&literal)
      .is_some_and(|encoded| matches_quoted_bytes(bytes, &encoded))
      .then_some(literal)
  }

  pub(crate) fn write(self, out: &mut impl Write, text: &str) -> Result<()> {
    let bytes = self
      .encode(text)
      .context("encode reconstructed Lua source")?;
    Ok(out.write_all(&bytes)?)
  }
}

fn decode<'a>(codec: &'static Encoding, bytes: &'a [u8]) -> Option<Cow<'a, str>> {
  codec
    .decode_without_bom_handling_and_without_replacement(bytes)
    .filter(|s| readable_text(s))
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
  decode(GB18030, path.as_bytes()).filter(|legacy| legacy != path)
}

// Only unambiguous printable strings vote on the interpretation of ambiguous ones.
fn infer(f: &Function) -> (&'static Encoding, &'static Encoding) {
  fn count(f: &Function, utf8: &mut usize, gb18030: &mut usize) {
    for k in &f.constants {
      let Constant::String(raw) = k else { continue };
      let bytes = raw.strip_suffix(&[0]).unwrap_or(raw);
      if bytes.is_ascii() {
        continue;
      }
      match (
        decode(UTF_8, bytes).is_some(),
        decode(GB18030, bytes).is_some(),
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
    (GB18030, UTF_8)
  } else {
    (UTF_8, GB18030)
  }
}

#[derive(Clone, Copy)]
pub(crate) struct LiteralEncoding {
  preferred: &'static Encoding,
  fallback: Option<&'static Encoding>,
  pub output: OutputEncoding,
}

impl LiteralEncoding {
  pub fn new(f: &Function, options: EncodingOptions) -> Self {
    let (preferred, fallback) = match options.strings {
      StringEncoding::Auto => {
        let (preferred, fallback) = infer(f);
        (preferred, Some(fallback))
      }
      StringEncoding::Utf8 => (UTF_8, None),
      StringEncoding::Gb18030 => (GB18030, None),
      StringEncoding::Named(codec) => (codec, None),
    };
    Self {
      preferred,
      fallback,
      output: options.output,
    }
  }

  pub(super) fn string_literal(self, bytes: &[u8], escaped: String) -> String {
    if self.preferred.is_ascii_compatible() && bytes.is_ascii() {
      return escaped;
    }
    let text = decode(self.preferred, bytes).or_else(|| decode(self.fallback?, bytes));
    let Some(text) = text else {
      return escaped;
    };
    if let Some(literal) = self.output.quote(&text, bytes) {
      return literal;
    }
    let hint = text
      .replace('\t', r"\t")
      .replace('\r', r"\r")
      .replace('\n', r"\n");
    let Some(hint_bytes) = self.output.encode(&hint) else {
      return escaped;
    };
    let mut sep = "=".to_owned();
    // Scan the emitted bytes because a multibyte encoding can use ']' as a trail byte.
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
