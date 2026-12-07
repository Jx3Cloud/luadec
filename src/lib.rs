//! Decode Lua 5.1 chunks according to their producer's serialized layout.
mod bytecode;
pub mod exports;
pub mod func;
mod ir;
pub mod listing;
mod pass;
mod registers;
mod render;
mod simplify;
pub mod source;
mod structure;
pub mod vm;
