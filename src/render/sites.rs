//! Identify layout choices by their original prototype and IR statement order.

use crate::ir::{Node, Stmt};
use std::collections::HashMap;
use std::sync::Arc;

pub(crate) struct RenderSelection<'a> {
  pub sites: &'a [RenderSite],
  pub iteration_scopes: bool,
}

pub(super) struct RenderChoices<'a> {
  selected: &'a [RenderSite],
  pub iteration_scopes: bool,
  reported: Vec<RenderSite>,
  // A render visits borrowed statements, often out of lexical order. Only
  // this lookup uses their addresses. Reported keys describe the original IR.
  statements: HashMap<*const Stmt, StatementSite>,
}

impl<'a> RenderChoices<'a> {
  pub fn new(root: &Node, selection: RenderSelection<'a>) -> Self {
    let mut statements = HashMap::new();
    index_prototype(root, "0", &mut statements);
    Self {
      selected: selection.sites,
      iteration_scopes: selection.iteration_scopes,
      reported: Vec::new(),
      statements,
    }
  }

  pub fn choose(&mut self, statement: &Stmt, layout: LayoutChoice) -> Option<usize> {
    let statement = self.statements.get(&std::ptr::from_ref(statement));
    debug_assert!(
      statement.is_some(),
      "a layout choice requires an IR statement"
    );
    let statement = statement?.clone();
    let site = RenderSite { statement, layout };
    let index = self.reported.len();
    let selected = self.selected.contains(&site);
    self.reported.push(site);
    selected.then_some(index)
  }

  pub fn into_sites(self) -> Vec<RenderSite> {
    self.reported
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RenderSite {
  statement: StatementSite,
  layout: LayoutChoice,
}

impl RenderSite {
  pub(crate) fn prototype(&self) -> &str {
    &self.statement.prototype
  }

  pub(crate) fn reuses_iteration_locals(&self) -> bool {
    self.layout == LayoutChoice::ReuseIterationLocals
  }

  pub(crate) fn shortens_iteration_scope(&self) -> bool {
    matches!(self.layout, LayoutChoice::ShortenIterationScope(_))
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct StatementSite {
  prototype: Arc<str>,
  ordinal: usize,
}

fn index_prototype(node: &Node, id: &str, statements: &mut HashMap<*const Stmt, StatementSite>) {
  if let Some(body) = &node.body {
    let mut ordinal = 0;
    index_block(body, &Arc::from(id), &mut ordinal, statements);
  }
  for (index, child) in node.children.iter().enumerate() {
    index_prototype(child, &format!("{id}.{index}"), statements);
  }
}

fn index_block(
  body: &[Stmt],
  prototype: &Arc<str>,
  ordinal: &mut usize,
  statements: &mut HashMap<*const Stmt, StatementSite>,
) {
  for statement in body {
    statements.insert(
      statement,
      StatementSite {
        prototype: prototype.clone(),
        ordinal: *ordinal,
      },
    );
    *ordinal += 1;
    match statement {
      Stmt::If(_, then_arm, else_arm) | Stmt::While(then_arm, _, else_arm, _) => {
        index_block(then_arm, prototype, ordinal, statements);
        index_block(else_arm, prototype, ordinal, statements);
      }
      Stmt::ElseIf(arms, otherwise) => {
        for (_, arm) in arms {
          index_block(arm, prototype, ordinal, statements);
        }
        index_block(otherwise, prototype, ordinal, statements);
      }
      Stmt::Locals(_, body, _)
      | Stmt::For(_, _, body, _)
      | Stmt::Each(_, _, _, body, _)
      | Stmt::Repeat(body, ..) => index_block(body, prototype, ordinal, statements),
      Stmt::Set(..)
      | Stmt::Call { .. }
      | Stmt::Return { .. }
      | Stmt::Break
      | Stmt::Empty
      | Stmt::Close { .. }
      | Stmt::List(..) => {}
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LayoutChoice {
  ArithmeticPrefix(usize),
  BooleanCallArgument,
  BooleanReturn,
  BranchLocals,
  EntryReturnLocals,
  FalseFallback(usize),
  FieldResult(usize),
  GuardedAssignment,
  StageGuardNegation(usize),
  LogicalAssignmentSplit(usize),
  LogicalValueBranches(usize, bool),
  LoopHeaderGuard,
  MaterializeFallback(usize),
  Receiver,
  ReturnLocal,
  ReturnedArray,
  ReturningLoop,
  SignedZeroLiteral,
  RetainGuardOperand(usize, usize, bool, usize),
  ContinueGuard(bool, usize),
  ContinueGuardThroughLoop(bool, usize),
  DeferLocals,
  GuardFallback(usize, usize),
  InitializeGuardResult(bool, usize),
  IterationLocals,
  NestedDeclarationOrder,
  RebindBranchLocal(usize),
  RetainOperand(usize),
  RetainStoredOperand(usize),
  RetainTableStore,
  ReuseLocals,
  ReuseIterationLocals,
  SequentialCallInitializers,
  SharedContinuation(bool),
  SharedContinuationGuard,
  SharedGuard,
  SharedGuardSwapped,
  SharedLoopBreak,
  SharedReturn,
  SharedTerminalElse,
  ShortcutAssignment,
  ShortcutReturn,
  StagedArithmetic,
  StageArithmeticLocal,
  StoreGuardField(usize, usize, bool, usize),
  ShortenScope(usize),
  ShortenIterationScope(usize),
  TerminalBreakElse,
}
