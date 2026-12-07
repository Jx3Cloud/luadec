# Decompiler analyses and transforms

[`Node::lift`](src/ir/prototype.rs#L26) lifts child prototypes first and builds the current function's instruction graph. The lowering passes recover its statement body. Capture scope recovery precedes the main simplifier. Entry nil propagation and declaration recovery follow it. The renderer selects source layouts from the finished body.

The [pass traits](src/pass.rs) give analysis, planning, and transformation distinct typed results. For short-circuit values, the analysis identifies operand ranges and edges. The planner groups operands in execution order and carries forward any live register writes the new expression would hide. The transform returns the statement with its original instruction span for subsequent operand and assignment recovery. During simplification, nil trimming returns a change to the scheduler, which refreshes the suffix's liveness before the scalar rewrite reads it.

Call frames, constructor batches, and parallel assignments use an [operand group](src/ir/origins.rs#L11) to identify the consumed statement prefix and its bytecode continuation. Their plans read the prototype's cached register liveness. In the backward sweep, the [analyzed suffix](src/simplify/suffix.rs#L7) pairs each statement with its live-out set, gives consumer rewrites access to the nearest statement, and hands grouped statements back in execution order.

## Lowering schedule

[`AnalyzeLoweringSchedule`](src/ir/lowering/schedule.rs#L42) partitions the decoded graph once per prototype. It indexes ordered runs of straight-line instructions and standalone control boundaries by bytecode position. Embedded closure bindings and extended `SETLIST` payloads are part of their producing instructions. Loop entry points have their own boundaries so the loop pass can claim the whole loop.

[`LowerFunction`](src/ir/lowering/retained.rs#L84) submits the initial range. [`LowerRegion`](src/ir/lowering.rs#L101) coordinates passes over that range and returns statements with their continuation. The [linear block pass](src/ir/lowering/linear.rs#L16) handles data operations in order. The [control transfer pass](src/ir/lowering/transfer.rs#L12) handles tests, jumps, and exits. Branch and loop passes can request smaller ranges on the same schedule. Each range keeps its own statement origins and pending open results. Register liveness and capture facts stay keyed to original bytecode positions.

## Analyses

| Analysis | Fact produced | Implementation |
| --- | --- | --- |
| Instruction decoding and payload boundaries | Typed operations and instruction extents. Closure bindings and extended list offsets belong to their producing instruction. | [Instruction graph](src/bytecode.rs#L56) |
| Register effects | Reads and successor-specific writes. `TESTSET` copies its source only on the corresponding edge. | [Instruction effects](src/bytecode/effects.rs) |
| Basic blocks | Block ranges, terminators, predecessors, and successors, including paired tests and jumps. | [Control-flow graph](src/structure/cfg.rs#L45) |
| Dominance | For each reachable block, which blocks every path from entry must traverse to reach it. Loop recovery uses dominance to check back edges. | [Dominators](src/structure/dominators.rs#L11) |
| Branch joins and arm boundaries | Candidate `if` and `else` ranges, their continuation, and whether execution can enter an arm in the middle. | [AnalyzeBranchRegion](src/structure/branches.rs#L23) |
| Iterator loop recognition | Entry, control registers, latch, and continuation for numeric and generic `for` loops. | [Iterator analysis](src/structure/iterators.rs#L21) |
| Iterator local allocation | A literal initializer for the occupied slot directly below the iterator's control registers. The analysis follows the typed register effects in the entry block, including intervening operand setup and stores. | [AnalyzeIteratorLocals](src/ir/local_layout.rs#L17) |
| Pre-test loop recognition | `while` candidates with a condition at entry and a closing jump from the body. Branches can share that continuation when Lua threads their jumps to the loop test. | [While analysis](src/structure/while_loop.rs#L16) |
| Post-test loop recognition | `repeat` candidates with a condition at the latch and paths that end each iteration. | [Repeat analysis](src/structure/repeat.rs#L32) |
| Guard paths | The order and grouping of tests whose true and false edges combine as `and` or `or`. | [Guard reducer](src/structure/short_circuit.rs#L36) |
| Short-circuit value regions | Operand setup ranges, jump senses, fallback range, result register, and join. Track fixed argument slots separately from a call or vararg's open result tail. | [AnalyzeValueRegion](src/structure/values.rs#L35) |
| Short-circuit binding evidence | A `TESTSET` copy into a separate result slot can preserve the tested local before a store, return, list write, or concatenation. | [AnalyzeTestSetBinding](src/ir/value_group.rs#L13) |
| Returned choice binding | Retain a local when the original short-circuit choice copies a higher temporary into its slot and returns from it. | [AnalyzeReturnedChoice](src/ir/stack/returned_choice.rs) |
| Operand frame after control flow | Follow forward edges through operations on existing slots to the first proven operand allocation on each continuing path. A frame above a tested or stored value can show that its slot remains reserved. | [AnalyzeFrameFrontier](src/ir/frames.rs) |
| Arithmetic operand frame | Follow register loads to an arithmetic operation that writes below the prepared operands. Check that the frame has no incoming or escaping register values and no intervening control entry. | [AnalyzeArithmeticOperandFrame](src/ir/frames.rs) |
| Operand frame after an entry guard | Follow parameter-only tests from function entry to the first proven allocations. The smallest continuing frame reveals locals implicitly initialized to nil on entry. | [AnalyzeEntryGuardFrame](src/ir/frames.rs) |
| Local initializer before an operand frame | A literal or nil initializer remains live after a call or test whose operands occupy higher slots. The initializer identifies the first free slot at its own entry. | [AnalyzeInitializerFrame](src/ir/frames.rs) |
| Unread initializer allocation | Preserve a dead literal or upvalue read when the next proven operand frame starts one register higher. Keep the allocation fact through capture-window simplification. | [AnalyzeDeadInitializerFrame](src/ir/frames.rs) |
| Call above a live initializer | Check that a value survives a call whose callee is loaded immediately above it. The lower value gives the boundary for any earlier reserved slots. | [AnalyzeCallAboveLiveInitializer](src/ir/frames.rs) |
| Unread initializers before a direct guard | Follow continuing guard paths past direct writes to the initialized slots and find the first allocations above them. Keep the initialized slots reserved when the original allocations show they were active, including slots initialized from upvalues. | [AnalyzeGuardedScalarFrame](src/ir/frames.rs) |
| Stored operand lifetime | Lowering preserves a field receiver, key, or stored value when later frame allocation depends on its slot. It also keeps a call result used as the receiver of a field read into an older local. | [AnalyzeStoredBinding](src/ir/local_layout.rs) · [AnalyzeFieldReceiver](src/ir/local_layout.rs) |
| Closure store allocation | Recognize the temporary frame containing a field operand and the stored closure. When the next frame opens above a preceding store's key, keep that key's local declaration. | [AnalyzeStoredFieldKey](src/ir/local_layout.rs) |
| Call result after an arithmetic read | Keep a call result as a local when arithmetic writes to an older slot and the next operand frame still starts above the result. | [AnalyzeArithmeticCallBinding](src/ir/local_layout.rs) |
| Stored value reference order | Follow dependencies from a store back through its value setup. Keep the value staged when an earlier constant or upvalue reference precedes the destination's first reference. | [AnalyzeStoredValueOrder](src/ir/assignments/order.rs) |
| Bytecode liveness | Registers that may still be read from an instruction or outgoing edge. Used to check whether lifting can absorb a write into an expression. | [AnalyzeRegisterLiveness](src/ir/flow.rs#L16) |
| Open captures | Locals that an existing closure can observe at a bytecode position. | [Capture data flow](src/ir/flow.rs#L255) |
| Statement origins | Bytecode ranges behind pending call operands, assignment setup, and unfinished table constructors. | [Statement origins](src/ir/origins.rs#L10) |
| Structured liveness | Live registers at a statement boundary, including loop back edges and `break` continuations. The rewrite sweep maintains these facts for its suffix. | [Structured liveness](src/simplify/liveness.rs#L32) · [Suffix facts](src/simplify/suffix.rs#L7) |
| Capture windows | Block cuts and protected slots for simplifying regions with different sets of open captures. The rewrite consumes the analysis and carries liveness back from each window's exit. | [AnalyzeCaptureWindows](src/simplify/windows.rs#L28) · [SimplifyCaptureWindows](src/simplify/windows.rs#L78) |
| Local allocation evidence | Whether a literal or nil initializer reserves space that a later call, guard, closure, or assignment expects. | [Lift-time initializer analysis](src/ir/local_layout.rs) · [Binding layout](src/simplify/binding_layout.rs) |
| Unread initializer before a closure | Retain the initializer when the next closure allocates directly above its slot and captures only bindings below its own frame. | [AnalyzeDeadInitializerFrame](src/ir/frames.rs) |
| Nil declarations before statement frames | Retain the full cleared range when captures prove its slots are locals or a completed statement allocates above it. Follow field closure stores and method frames that start with calls returning one result. Check that control cannot enter the frame past the clear. | [AnalyzeNilStatementFrame](src/ir/frames.rs) · [Closure and field frames](src/ir/flow.rs) |
| Guard local evidence | A truth test can consume the last read of a local whose slot is still reserved on the continuing edge. The following operand frame supplies the slot boundary. | [AnalyzeGuardLocal](src/ir/local_layout.rs#L14) |
| Tested call result | Follow comparison operand loads back to a copy into a local. Match that copy and any higher result stores with the fixed result window of the call. | [AnalyzeTestedCallLocal](src/ir/guards.rs#L13) |
| Entry nil reservations | Tests or in-place parameter setup can precede the first allocation above the inputs. Its register base reveals the implicit locals already reserved at entry. | [AnalyzeEntryNilAfterPrefix](src/ir/prototype/reservations.rs#L16) |
| Shared entry local across branch arms | Match a direct field write in one arm with a computed write to the same slot in the other. Check that the alternate arm and the continuation allocate above that slot before reserving it at entry. | [AnalyzeEntryBranchFrame](src/ir/frames.rs) |
| Nil and copied-result reservations | Enclosing slots reserved by entry locals or nil clears, and temporary groups fed by fixed call or vararg results. Used during declaration recovery. | [AnalyzeNilReservations](src/ir/prototype/reservations.rs#L176) |
| Nil expression operands | Recognize `LOADNIL` ranges consumed by expressions, including short-circuit fallbacks with a conditional register copy and call arguments before inline callbacks. Follow decoded branch and closure boundaries and check captures and live registers before releasing argument slots. | [AnalyzeNilOperands](src/ir/prototype/reservations/nil_operands.rs) |

## Lifting transforms

| Transform | Input and result | Implementation |
| --- | --- | --- |
| Register loads and stores | Lift moves, constants, fields, globals, upvalues, and arithmetic into assignments and expressions. | [Linear instructions](src/ir/linear.rs#L19) |
| Explicit nil assignment | Lift a `LOADNIL` register range into a nil assignment. Preserve unread clears when the next allocation proves those slots are reserved. | [LiftNilAssignment](src/ir/assignments.rs) · [Initializer layout](src/ir/local_layout.rs) |
| Branch statements | Lift branch arms to `If` or `ElseIf` and resume at the branch continuation. | [LiftBranchRegion](src/ir/branches.rs#L619) |
| Compound guards | Lift related tests into a lazy predicate with the test order and grouping recovered from their edges. | [Compound guard lifting](src/ir/guards.rs#L940) |
| Short-circuit values | Lift tested operands and fallback setup into a value-producing expression. Preserve the selected operand, capture visibility, and the result register. Recover a literal `true` when a jump selects its load and the fallback bypasses the boolean loads. Keep repeated tests as a guard when their scratch result is dead and the next operand frame reuses its slot. | [AnalyzeValueRegion](src/structure/values.rs) · [PlanValueGroup](src/ir/value_group.rs#L10) · [LiftValueGroup](src/ir/value_group.rs#L24) |
| Boolean materialization | Lift branches and literal boolean loads into a boolean-producing expression where their join and result agree. | [Boolean value lifting](src/ir/values.rs#L121) |
| `TESTSET` with an explicit branch | Represent the copy on the proper branch when it remains a separate statement. | [Edge-copy lifting](src/ir/branches.rs#L525) |
| Loop statements | Lift a loop candidate into `While`, `Repeat`, `For`, or `Each`, retaining iteration-local capture boundaries. | [AnalyzeLoopRegions](src/structure.rs#L49) · [LiftLoopRegion](src/ir/loops.rs#L80) |
| Shared loop break | Group consecutive tests when their exit edges lead to the same break and the second test has no other entry. A short-circuit assignment can supply the test's input. | [While analysis](src/structure/while_loop.rs) · [FoldSharedLoopBreak](src/ir/loops.rs) |
| Loop exits | Lift jumps targeting the enclosing loop's exit into `break`, including conditional exits. | [Jump lifting](src/ir/branches.rs#L84) · [Conditional break](src/ir/branches.rs#L332) |
| Call operand folding | Fold a prepared callee and its arguments into a call, consuming the corresponding setup only when admissible. | [PlanCallFrame](src/ir/stack.rs#L230) |
| Call arguments with captures | Fold a fixed call with no results and a capturing argument before later locals can reuse its temporary slots. Check the call site's live registers, open captures and instruction entry edges. | [PlanCapturedCallFrame](src/ir/stack/captured_call.rs) · [PlanCapturedCallOperands](src/simplify/capture_setup.rs) |
| Method operand grouping | Recover a method call from its receiver lookup and ordered argument spans. Short-circuit arguments carry their result register into lowering, and liveness checks keep scratch writes private. | [PlanMethodCall](src/ir/method.rs) · [AnalyzeBranchedMethod](src/ir/method/arguments.rs) |
| Fixed and open result handling | Keep a call or `...` with open results pending until an open-arity consumer consumes it. Lift a tail call into a return of its results. | [Stack lifting](src/ir/stack.rs#L21) |
| Open call frames | Fold the ordered callee and argument setup into an open-input call. Verify that the temporary slots have no captures or live values beyond the call. | [PlanOpenCallFrame](src/ir/stack/open_call.rs) |
| Table allocation and list batches | Lift `NEWTABLE` and `SETLIST`. Fold a list batch into its originating table when the setup and register effects permit it. | [LiftConstructor](src/ir/constructors.rs#L28) · [PlanListBatch](src/ir/constructors.rs#L91) |
| List field bindings | Keep reads from below the table's allocation attached to their enclosing locals when recovering the list expressions. | [Register load lifting](src/ir/linear.rs) |
| Closure binding | Lift a closure with its child prototype index and ordered local or enclosing upvalue bindings. | [Closure lifting](src/ir/lowering/linear.rs#L161) |
| Close boundaries | Carry the affected bindings and their liveness into scope recovery. A close just before a shared return can supply a lexical boundary when its declaration layout can be recovered. | [Local close lifting](src/ir/local_layout.rs) |
| Parallel assignment recovery | Replace staged register moves and stores with a parallel assignment while instruction origins and evaluation order are available. A following closure can identify the next frame when all its local captures are below it and no staged result survives. | [PlanParallelAssignment](src/ir/assignments.rs) |
| Initializer layout preservation | Keep a literal explicit or end its scope before reuse when `-O0` finds evidence of the original allocation. | [Initializer layout](src/ir/local_layout.rs#L71) |
| Guard local preservation | Keep the tested binding explicit when the allocation on the continuing edge shows its slot stays occupied. | [PreserveGuardLocal](src/ir/local_layout.rs#L54) |
| Enclosing writes across a guard | Read the join's operand frame and walk past the test's scratch writes to find initializers. Preserve arm writes into those slots even when the assigned values are unread. | [RetainGuardBindings](src/ir/guards/bindings.rs) |
| Unreachable suffix recovery | At `-O0`, recover suitable regions after a terminal statement when incoming edges and the enclosing region allow it. | [RetainDeadBlock](src/ir/lowering/retained.rs#L8) · [LowerRetainedRange](src/ir/lowering/retained.rs#L137) |

## Scope recovery and IR rewrites

[`simplify::block`](src/simplify.rs#L121) prepares capture windows, simplifies their child blocks, and schedules bounded backward sweeps. [`rewrite::block`](src/simplify/rewrite.rs#L13) coordinates the local rewrites and refreshes suffix liveness when a rewrite changes it. Prototype-level passes also run before and after those sweeps.

Large blocks are simplified in bounded windows. Once constructor folding reduces a capture-free block to one window, a final sweep can rejoin enclosing tables and assignments that straddled the original cuts.

| Transform | Input and result | Implementation |
| --- | --- | --- |
| Capture scope recovery | Group local declarations and closing boundaries into lexical scopes. Use bytecode liveness at each `CLOSE` and iterator control slots to distinguish active locals from registers reused by later declarations. Direct writes in conditional arms can update an iterator binding later read by a closure. | [PlanTerminalBindings](src/simplify/scopes.rs#L250) · [RecoverCloseScopes](src/simplify/scopes.rs#L308) |
| Operand setup before capture | Simplify the straight-line prefix of an exiting branch while keeping every value needed by the capture or the remainder of the branch. Declaration recovery then sees completed call results and can distinguish them from earlier temporaries. | [FoldPrivateCaptureSetup](src/simplify/scopes/capture_prefix.rs) |
| Captured call setup | Fold a prepared call in the window where its new capture and the operands that create it can be handled together. | [Captured calls](src/simplify/capture_setup.rs#L293) |
| Capture window for a stored closure | Keep a field's large constant key with its closure and store when the receiver already occupies a lower register. | [Closure capture setup](src/simplify/capture_setup.rs) |
| Staged assignment folding | Recover parallel field, indexed, or other staged stores in structured IR using live slots and operand order. | [PlanStagedAssignment](src/simplify/assignments.rs#L19) |
| Padded parallel assignments | Recognize a contiguous nil clear before the copies into existing locals. Let Lua supply the missing results and preserve single-result adjustment for the final expression. | [Staged nil padding](src/simplify/assignments.rs) |
| Record and list constructor folding | Merge compatible field stores and list batches into a table expression while preserving field order and captured reads. | [Constructor rewrites](src/simplify/constructors.rs#L11) |
| Iterator setup folding | Move an iterator-producing call or vararg into the generic `for` header when its control slots can be released. | [FoldIteratorSetup](src/simplify/iterator_setup.rs#L9) |
| Grouped nil trimming | Remove redundant destinations from a multi-register nil assignment. Substitute a provably nil value into the immediate consumer where allowed. | [Nil group rewrite](src/simplify/bindings.rs#L30) |
| Scalar substitution | Inline a temporary into its consumer when liveness, evaluation order, and captures allow the slot to be released. Indexed reads of native tables observe the table register after key preparation. Preserve a stored negation when a short-circuit choice tests and updates its slot. | [Scalar binding rewrite](src/simplify/bindings.rs) · [Binding layout](src/simplify/binding_layout.rs) · [Propagation](src/simplify/propagation.rs) |
| Callable alias folding | At `-O3`, fold a private global or field lookup into its sole use as a call target. Keep lookups that run before intervening effects, must run unconditionally, or are needed by another use. | [FoldCalleeAlias](src/simplify/bindings.rs) |
| Unused scalar initializer removal | Discard a dead, inert binding when permitted by the profile. `-O3` allows additional removal of unused literal initializers. | [Scalar binding rewrite](src/simplify/bindings.rs) |
| Expression simplification | Fold known truthiness, simplify selected negations, and recover a method call where receiver evaluation is preserved. | [Expression rewrites](src/simplify/expressions.rs#L35) |
| Branch assignments to values | Replace eligible arms writing the same slot with a short-circuit or boolean expression that yields the same value on each path. | [PlanAssignedChoice](src/simplify/choices.rs#L9) |
| Truthiness-only test cleanup | Remove double negation in positions that inspect only truthiness. Value-producing uses can still need boolean coercion. | [NormalizeTest](src/simplify/choices.rs#L132) |
| Terminal return folding | At `-O3`, fold eligible single-result return arms into one lazy expression when it yields the same selected value. | [PlanTerminalReturn](src/simplify/choices.rs#L216) |
| Implicit nil propagation | Replace reads of still-fresh non-argument registers in assignments or returns with `nil`, including an upvalue write with no preceding `LOADNIL`. | [PropagateInitialNil](src/simplify.rs#L49) |
| Lexical initializer recovery | Turn first writes to private registers into local declarations, using nil and result reservations to protect enclosing slots. | [RecoverDeclarations](src/ir/prototype/reservations.rs#L265) |
| Loop setup declarations | Give each private setup value a declaration that starts at its initializer and lasts to the end of the iteration, including the exit test. | [Loop scope recovery](src/simplify/initializers.rs) |
| Repeat test declarations | Keep a private binding inside its repeat when the first statement initializes it and the until test reads it. | [Repeat scope recovery](src/simplify/initializers.rs) |
| Nil updates inside an iterator | Keep a branch initializer in the branch when the iterator allocates immediately above it, can set it to nil, and the loop suffix still reads it. | [Iterator nil updates](src/simplify/initializers.rs) |
| Branch-local nil reservations | Let an earlier branch reuse a slot when the later nil initializer belongs to another arm and its value stays private across the join. | [Initializer suffix facts](src/simplify/initializers.rs) |
| Entry local scope exit | End an entry binding before a later call or iterator reuses its slot and the remaining statements have no free references in that register range. | [PlanEntryScopeExits](src/ir/prototype/reservations.rs#L92) |
| Scope exit before operand reuse | Keep an initializer and its users together until a later operand frame reuses the slot. Track each successive binding using the same registers, including call results that occupy several slots. | [PlanFrameScopes](src/simplify/frame_scopes.rs#L16) · [RecoverFrameScopes](src/simplify/frame_scopes.rs#L11) |
| Table scope before captured reuse | End an uncaptured table frame before a second constructor allocates at the same base. Place later declarations at their first writes within the old frame and check intervening allocations, captures, and liveness before releasing it. | [RecoverTableFrameScopes](src/simplify/frame_scopes.rs) |
| Scope exit before a closure store | End a consecutive group of literal locals when a later closure store reuses their frame. Check each first use, intervening allocations, captures, and liveness at the store. | [RecoverLiteralFrameScopes](src/simplify/frame_scopes.rs) |
| Redundant close removal | Prune close markers whose effects are already accounted for by the recovered scopes and cells. | [Close cleanup](src/simplify/scopes.rs#L1336) |

## Source layout decisions

The renderer's planners consume the structured IR and the registers declared in its current scope. The writer emits the resulting layout. The solver refers to a [layout choice](src/render/sites.rs#L46) by prototype path, statement position in that prototype's IR, and layout kind. When composing lifts, the solver keeps the accepted lift settings and choices for unchanged prototypes. A prototype whose lift changes is eligible for fresh choices.

| Decision | What the renderer can choose | Implementation |
| --- | --- | --- |
| Declarations and lexical exits | Place `local` declarations and `do` boundaries where slots become available for reuse. | [PlanLocalBlock](src/render/lifetime.rs#L32) · [PlanDeclarations](src/render/lifetime.rs#L218) |
| Guard operand placement | Materialize a receiver, comparison, or tested value in a local when the source layout needs that slot. | [Guard planning](src/render/guard.rs) |
| Shared branch continuations | Choose a layout for a continuation reached after branch-local setup, including an explicit exit where appropriate. | [PlanConditional](src/render/conditional.rs#L27) · [Continuation analysis](src/render/continuation.rs#L40) |
| Assignment layout | Choose a source form for parallel writes, indirect targets, and branch-local assignment setup using the original allocation evidence. | [PlanAssignment](src/render/assignment.rs#L65) |
| Loop layout | Choose a direct `while` header or explicit condition setup, and plan captured `repeat` tests. | [PlanWhile](src/render/loops.rs#L27) |
| Terminal return layout | Choose an explicit terminal `else`, a shortcut return, or a loop layout that places a return inside the loop. | [PlanTerminal](src/render/terminal.rs#L40) · [PlanReturningLoop](src/render/terminal.rs#L115) |
| Call, return, and literal spelling | Plan value materialization for returns and call arguments. Choose signed-zero spelling using the chunk's declared number model. | [PlanReturn](src/render/value.rs#L27) · [Signed zero](src/render/value.rs) |
| Callable alias names | Use direct call targets as naming evidence. Give a surviving global alias a name derived from that global when its assignments agree. Existing debug names and collision checks apply. | [AnalyzeCalleeReads](src/render/names.rs) |
| Compiler-checked alternatives | With `--solve`, compile alternate layouts and selected lifts. Accept only trials that fix at least one differing prototype and preserve previously exact prototypes. | [Layout solver](src/source/solve.rs) |

## Regression examples

- **Nil assignment.** The [initial nil fixture](tests/fixtures/initial_nil.lua) exercises omitted `LOADNIL`, captured slots, and multiple results. [Generated nil declarations](tests/roundtrip.rs#L2423) exercise explicit groups and register reuse.
- **Short-circuiting.** The [grouped guards fixture](tests/fixtures/grouped_guards.lua) checks evaluation order in truth tests. The [value choices fixture](tests/fixtures/value_choices.lua) checks which operand is returned and how many values reach the caller. The [group liveness regression](src/ir/value_group.rs#L339) checks that a live slot from an earlier operand prevents the larger rewrite.
- **Parallel assignment.** [Generated indexed assignments](tests/roundtrip.rs#L1781) check conflicting receiver and key operands. [Generated call and vararg assignments](tests/roundtrip.rs#L10446) check result arity.
- **Layout identity.** The [independent-lift regression](src/source/solve.rs#L394) uses a choice from one IR tree on a separately allocated tree and checks that it selects the same statement within the same prototype. A second [solver regression](src/source/solve.rs#L348) checks that capture-scope search uses decoded `CLOSE` instructions, including when a `SETLIST` payload has the same low bits.
