//! Typed operations scheduled by the decompiler's lifting and rewrite stages.

/// Derive facts from an instruction graph or IR snapshot.
pub(crate) trait Analyze<Input> {
  type Facts;

  fn analyze(&self, input: Input) -> Self::Facts;
}

/// Build a candidate edit using the input and its current facts.
pub(crate) trait Plan<Input> {
  type Edit;

  fn plan(&self, input: Input) -> Option<Self::Edit>;
}

/// Lift a group or apply an IR rewrite and return its result to the caller.
pub(crate) trait Transform<Input> {
  type Output;

  fn apply(&self, input: Input) -> Self::Output;
}
