use std::io::Read;

use clap::Parser;
use snafu::{ResultExt, Snafu, Whatever};

use crate::func::Header;

/// Simple program to greet a person
#[derive(clap::Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
  name: String,
}

pub mod func;

#[derive(Snafu, Debug)]
pub enum LuaError {
  #[snafu(display("not enough length whenb parseing {parsing} at -{pos}, expect {expect}."))]
  NotEnoughLength {
    pos: usize,
    expect: usize,
    parsing: &'static str,
  },
  #[snafu(display("format at -{pos}"))]
  Signature { pos: usize, found: [u8; 4] },
}

pub type Result<T, E = LuaError> = std::result::Result<T, E>;

fn main() -> Result<(), Whatever> {
  let args = Args::parse();

  let content = {
    let mut buf = Vec::new();
    let mut file = std::fs::File::open(&args.name).whatever_context("open file")?;
    file.read_to_end(&mut buf).whatever_context("load file")?;
    buf
  };
  let input = content.as_slice();
  let (input, header) = Header::parse(input).whatever_context("load header")?;
  println!("header: {:x?}", header);
  let (input, i) = header
    .parse_function(input)
    .whatever_context("load function")?;
  println!("function: {:?}", i);
  println!("left: {}", input.len());
  Ok(())
}
