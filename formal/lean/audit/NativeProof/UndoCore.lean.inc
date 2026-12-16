import HistoryOwnership
import RestoreExecution

/-!
Execution of the projected undo body. An owned register must be consumed
exactly once. Box identifiers follow the nodes through the local variables
and the fields of the store. The two labels distinguish the caller's map
from the temporary empty map even when their contents are equal.

The restore call is an explicit yield point. The continuation receives
an arbitrary post-call table, status and list of allocation requests.
-/
namespace NativeProof.UndoCore
open GetAllocation HistoryTable HistoryRun HistoryOwnership

abbrev Chain := List (Nat × Node)

inductive MapId where
  | original
  | temporary
  deriving DecidableEq

inductive Place where
  | reg (id : Nat)
  | field (base index : Nat)
  | boxed (base index : Nat)
  deriving DecidableEq

inductive Operand where
  | move (id : Nat)
  | copy (id : Nat)
  | flag (b : Bool)

inductive Value where
  | history (xs : Chain)
  | box (head : Nat × Node) (tail : Chain)
  | table (id : MapId) (t : TableState)
  | status (ok : Bool)
  | flag (b : Bool)
  | error
  | reply (r : Reply)

def copyable : Value → Bool
  | .history _ | .box .. | .table .. => false
  | _ => true

structure Frame where
  slots : List (Place × Value)
  dropped : List MapId := []
  released : List Nat := []
  calls : List Nat := []

def init (t : TableState) (xs : Chain) : Frame :=
  { slots := [(.field 0 0, .table .original t), (.field 0 1, .history xs)] }

def lookup (s : Frame) (p : Place) : Option Value := s.slots.lookup p

def put (s : Frame) (p : Place) (x : Value) : Option Frame := do
  if (lookup s p).isSome then failure
  return { s with slots := (p, x) :: s.slots }

def erase (p : Place) : List (Place × Value) → List (Place × Value)
  | [] => []
  | (q, v) :: more => if p = q then more else (q, v) :: erase p more

def take (s : Frame) (p : Place) : Option (Value × Frame) := do
  let x ← lookup s p
  return (x, { s with slots := erase p s.slots })

def read (s : Frame) : Operand → Option (Value × Frame)
  | .flag b => some (.flag b, s)
  | .move i => take s (.reg i)
  | .copy i => do
    let x ← lookup s (.reg i)
    if copyable x then return (x, s) else failure

structure Report where
  owner : MapId
  table : TableState
  live : Chain
  dropped : List MapId
  released : List Nat
  calls : List Nat
  reply : Reply

inductive Trace where
  | fault
  | done (x : Report)
  | ask (id : MapId) (table : TableState) (key : Bytes) (prev : Option Bytes)
      (resume : TableRun → Trace)

abbrev Next := Frame → Trace
abbrev Step := Next → Next

def checked (next : Next) : Option Frame → Trace
  | none => .fault
  | some x => next x

def block : List Step → Step
  | [], next => next
  | step :: rest, next => step (block rest next)

def assign (p : Place) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  put s p x

def emptyStack (i : Nat) : Step := fun next s => checked next (put s (.reg i) (.history []))
def newMap (i : Nat) : Step := fun next s => checked next (put s (.reg i) (.table .temporary initial))

def someBox (i : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.box head tail, s) ← read s op | failure
  put s (.reg i) (.history (head :: tail))

def result (i tag : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match tag, x with
  | 0, .flag ok => put s (.reg i) (.reply (if ok then .yes else .no))
  | 1, .error => put s (.reg i) (.reply .error)
  | _, _ => failure

def release (p : Place) : Step := fun next s => checked next do
  let (x, s) ← take s p
  match x with
  | .table id _ => return { s with dropped := id :: s.dropped }
  | .history xs => return { s with released := xs.map Prod.fst ++ s.released }
  | .box head tail => return { s with released := head.1 :: (tail.map Prod.fst ++ s.released) }
  | _ => failure

-- The old owner is transferred to the destination without being dropped.
-- A write through the box changes just its rest field and keeps its token.
def replace (i : Nat) (p : Place) (op : Operand) : Step := fun next s => checked next do
  let (new, s) ← read s op
  match p with
  | .boxed j 2 =>
    let .history rest := new | failure
    let (.box head tail, s) ← take s (.reg j) | failure
    let s ← put s (.reg j) (.box head rest)
    put s (.reg i) (.history tail)
  | _ =>
    let (old, s) ← take s p
    let s ← put s p new
    put s (.reg i) old

def restore (dst : Nat) (target key prev : Place) : Step := fun next s =>
  match target, key, prev with
  | .reg m, .boxed a 0, .boxed b 1 =>
    match take s (.reg m), lookup s (.reg a), lookup s (.reg b) with
    | some (.table owner t, rest), some (.box x _), some (.box y _) =>
      .ask owner t x.2.key y.2.previous fun r => checked next do
        let s ← put rest (.reg m) (.table owner r.state)
        let ok := match r.reply with | .ok _ => true | .error _ => false
        put { s with calls := s.calls ++ r.calls } (.reg dst) (.status ok)
    | _, _, _ => .fault
  | _, _, _ => .fault

inductive Pattern where
  | absent
  | bind (tag : Nat) (dst : Option Nat)

def bindPayload (s : Frame) (dst : Option Nat) (x : Value) : Option Frame :=
  match dst with
  | some i => put s (.reg i) x
  | none => if copyable x then some s else none

def dispatch (next : Next) (s : Frame) (x : Value) : List (Pattern × List Step) → Trace
  | [] => .fault
  | (pat, body) :: more =>
    match pat, x with
    | .absent, .history [] => block body next s
    | .bind 1 dst, .history (head :: tail) =>
      checked (block body next) (bindPayload s dst (.box head tail))
    | .bind 1 dst, .status false => checked (block body next) (bindPayload s dst .error)
    | .bind 0 none, .status true => block body next s
    | _, _ => dispatch next s x more

def branch (op : Operand) (arms : List (Pattern × List Step)) : Step := fun next s =>
  match read s op with
  | none => .fault
  | some (x, rest) => dispatch next rest x arms

-- No owned local may survive the return. The store must still be initialized.
def exit (op : Operand) : Step := fun _ s =>
  let done : Option Report := do
    let (.reply r, s) ← read s op | failure
    let (.table owner t, s) ← take s (.field 0 0) | failure
    let (.history xs, s) ← take s (.field 0 1) | failure
    if s.slots.all (fun slot => copyable slot.2) then
      return ⟨owner, t, xs, s.dropped, s.released, s.calls, r⟩
    else failure
  match done with
  | none => .fault
  | some o => .done o

def run (code : List Step) (t : TableState) (xs : Chain) : Trace :=
  block code (fun _ => .fault) (init t xs)

abbrev Restore := Nat → Place → Place → Place → Step

def projected (restore : Restore) : List Step :=
@body@

def body := projected restore

def finalSteps : Next :=
@final@

def decision : Step :=
@decision@

def afterCall (choose : Step) : Next :=
@resume@

def suspended (t : TableState) (head : Nat × Node) (tail : Chain) : Frame :=
  { slots := [(.reg 10, .table .original t), (.field 0 0, .table .temporary initial),
              (.reg 7, .box head tail), (.field 0 1, .history [])] }

-- Small block lemmas keep the normalization of each frame local. Their
-- continuations are arbitrary and cannot silently skip a later instruction.
private def detached (t : TableState) (xs : Chain) : Frame :=
  { slots := [(.reg 3, .history xs), (.field 0 1, .history []), (.field 0 0, .table .original t)] }

private theorem detach (t : TableState) (xs : Chain) (rest : List Step) (k : Next) :
    block (emptyStack 1 :: replace 2 (.field 0 1) (.move 1) ::
      assign (.reg 3) (.move 2) :: rest) k (init t xs) = block rest k (detached t xs) := by rfl

private def boundHead (t : TableState) (head : Nat × Node) (tail : Chain) : Frame :=
  { slots := [(.reg 5, .box head tail), (.field 0 1, .history []), (.field 0 0, .table .original t)] }

private theorem enterPresent (t : TableState) (head : Nat × Node) (tail : Chain)
    (missing present : List Step) (k : Next) :
    branch (.move 3) [(.absent, missing), (.bind 1 (some 5), present)] k
      (detached t (head :: tail)) = block present k (boundHead t head tail) := by rfl

private theorem saveMap (t : TableState) (head : Nat × Node) (tail : Chain)
    (rest : List Step) (k : Next) :
    block (assign (.reg 7) (.move 5) :: newMap 8 :: replace 9 (.field 0 0) (.move 8) ::
      assign (.reg 10) (.move 9) :: rest) k (boundHead t head tail) =
      block rest k (suspended t head tail) := by rfl

theorem reached (invoke : Restore) (t : TableState) (head : Nat × Node) (tail : Chain) :
    run (projected invoke) t (head :: tail) =
      invoke 11 (.reg 10) (.boxed 7 0) (.boxed 7 1) (afterCall decision) (suspended t head tail) := by
  rw [run, projected, detach, block, enterPresent, saveMap]
  rfl

def restored (head : Nat × Node) (tail : Chain) (r : TableRun) : Frame :=
  let ok := match r.reply with | .ok _ => true | .error _ => false
  { slots := [(.field 0 0, .table .original r.state), (.reg 12, .status ok), (.reg 11, .status ok),
              (.reg 7, .box head tail), (.field 0 1, .history [])]
    dropped := [.temporary], calls := r.calls }

theorem reinstalled (choose : Step) (t : TableState) (head : Nat × Node) (tail : Chain) :
    restore 11 (.reg 10) (.boxed 7 0) (.boxed 7 1) (afterCall choose) (suspended t head tail) =
      .ask .original t head.2.key head.2.previous
        (fun r => choose finalSteps (restored head tail r)) := by rfl

/-- A caller with no history returns false, with no request or drop. -/
theorem empty (t : TableState) :
    run body t [] = .done ⟨.original, t, [], [], [], [], .no⟩ := by
  rw [run, body, projected, detach]
  rfl

def expected (head : Nat × Node) (tail : Chain) (r : TableRun) : Report :=
  match r.reply with
  | .error _ => ⟨.original, r.state, head :: tail, [.temporary], [], r.calls, .error⟩
  | .ok _ => ⟨.original, r.state, tail, [.temporary], [head.1], r.calls, .yes⟩

private theorem ask_eq (id : MapId) (t : TableState) (k : Bytes) (v : Option Bytes)
    (f g : TableRun → Trace) (agree : ∀ r, f r = g r) :
    Trace.ask id t k v f = Trace.ask id t k v g := by rw [funext agree]

private def withError (head : Nat × Node) (tail : Chain) (t : TableState)
    (err : Unit) (calls : List Nat) : Frame :=
  let s := restored head tail ⟨t, .error err, calls⟩
  { s with slots := (.reg 14, .error) :: s.slots }

private theorem enterError (head : Nat × Node) (tail : Chain) (t : TableState) (err : Unit)
    (calls : List Nat) (failed passed : List Step) (k : Next) :
    branch (.copy 12) [(.bind 1 (some 14), failed), (.bind 0 none, passed)] k
      (restored head tail ⟨t, .error err, calls⟩) = block failed k (withError head tail t err calls) := by rfl

private theorem enterOk (head : Nat × Node) (tail : Chain) (t : TableState) (old : Option Bytes)
    (calls : List Nat) (failed passed : List Step) (k : Next) :
    branch (.copy 12) [(.bind 1 (some 14), failed), (.bind 0 none, passed)] k
      (restored head tail ⟨t, .ok old, calls⟩) =
        block passed k (restored head tail ⟨t, .ok old, calls⟩) := by rfl

private def saved (head : Nat × Node) (tail : Chain) (t : TableState) (calls : List Nat) : Frame :=
  { slots := [(.field 0 1, .history (head :: tail)), (.reg 14, .error),
              (.field 0 0, .table .original t), (.reg 12, .status false), (.reg 11, .status false)]
    dropped := [.temporary], calls := calls }

private theorem restoreHead (head : Nat × Node) (tail : Chain) (t : TableState) (err : Unit)
    (calls : List Nat) (rest : List Step) (k : Next) :
    block (someBox 15 (.move 7) :: release (.field 0 1) ::
      assign (.field 0 1) (.move 15) :: rest) k (withError head tail t err calls) =
        block rest k (saved head tail t calls) := by rfl

private def popped (head : Nat × Node) (tail : Chain) (t : TableState) (calls : List Nat) : Frame :=
  { slots := [(.field 0 1, .history tail), (.reg 7, .box head []),
              (.field 0 0, .table .original t), (.reg 12, .status true), (.reg 11, .status true)]
    dropped := [.temporary], calls := calls }

private theorem saveTail (head : Nat × Node) (tail : Chain) (t : TableState) (old : Option Bytes)
    (calls : List Nat) (rest : List Step) (k : Next) :
    block (emptyStack 17 :: replace 18 (.boxed 7 2) (.move 17) :: release (.field 0 1) ::
      assign (.field 0 1) (.move 18) :: rest) k (restored head tail ⟨t, .ok old, calls⟩) =
        block rest k (popped head tail t calls) := by rfl

-- The observed map argument, saved key, saved value and every continuation
-- are determined by executing the projected block.
theorem nonempty (t : TableState) (head : Nat × Node) (tail : Chain) :
    run body t (head :: tail) =
      .ask .original t head.2.key head.2.previous (fun r => .done (expected head tail r)) := by
  rw [body, reached, reinstalled]
  apply ask_eq
  intro r
  obtain ⟨next, reply, calls⟩ := r
  cases reply with
  | error e =>
    rw [decision, enterError, restoreHead]
    rfl
  | ok old =>
    rw [decision, enterOk, saveTail]
    rfl

abbrev Contract := TableState → Bytes → Option Bytes → Option TableRun

def resolve (impl : Contract) : Trace → Option Report
  | .fault => none
  | .done r => some r
  | .ask _ t k v resume => do
    let r ← impl t k v
    resolve impl (resume r)

def routine (f : Nat) : Contract := fun t k v => RestoreExecution.execute t k v f

def observe (l : Ledger) (o : Report) : Result × Ledger :=
  (⟨⟨o.table, o.live.map Prod.snd⟩, o.reply, o.calls⟩,
   ⟨l.issued, o.live, o.released ++ l.released⟩)

def linked (s : State) (l : Ledger) (f : Nat) : Option (Result × Ledger) :=
  (resolve (routine f) (run body s.table l.live)).map (observe l)

/-- Agreement requires neither a valid table nor unique identifiers.
The only precondition relates the tagged input chain to the input stack. -/
theorem corresponds (s : State) (l : Ledger) (f : Nat) (nodes : l.live.map Prod.snd = s.stack) :
    linked s l f = (execute s f .undo).map (fun r => (r, advance l (event s .undo f r.reply))) := by
  obtain ⟨t, stack⟩ := s
  obtain ⟨issued, live, released⟩ := l
  change live.map Prod.snd = stack at nodes
  subst stack
  cases live with
  | nil =>
    simp only [linked, empty, resolve]
    rfl
  | cons head tail =>
    simp only [linked, nonempty, resolve, routine, RestoreExecution.agrees, execute, List.map_cons]
    cases prepare t head.2.key head.2.previous (fees true head.2.key head.2.previous none) f with
    | none => rfl
    | some r =>
      obtain ⟨post, reply, calls⟩ := r
      cases reply <;> rfl

/-- A valid input and balanced ledger always reach a return. Exactly the
issued tokens are accounted for and no token appears twice. -/
theorem correct (s : State) (l : Ledger) (f : Nat) (good : Good s) (owned : Balanced l s.stack) :
    ∃ r next, linked s l f = some (r, next) ∧ execute s f .undo = some r ∧
      Correct s .undo r ∧ Balanced next r.state.stack ∧ (ids next ++ next.released).Nodup := by
  obtain ⟨r, ran, valid⟩ := execute_correct s .undo f good trivial
  have ok := balance _ _ _ _ owned (transfer _ _ _ _ good (show allowed .undo from trivial) ran)
  exact ⟨_, _, by rw [corresponds s l f owned.nodes, ran]; rfl, ran, valid, ok, unique _ _ ok⟩

/-- Failure restores the original table and the same chain, including all
identifiers, and leaves the release log unchanged. -/
theorem error_rollback (s : State) (l : Ledger) (f : Nat) (r : Result) (next : Ledger)
    (good : Good s) (owned : Balanced l s.stack)
    (ran : linked s l f = some (r, next)) (err : r.reply = .error) :
    r.state = s ∧ next = l := by
  obtain ⟨out, done, valid⟩ := execute_correct s .undo f good trivial
  rw [corresponds s l f owned.nodes, done] at ran
  cases Option.some.inj ran
  exact ⟨valid.2.2.1 err, by rw [err]; rfl⟩

-- Exercise two edited bodies and both edited restore branches.
@edits@

theorem changed_empty_reply (t : TableState) :
    run falsePositive t [] = .done ⟨.original, t, [], [], [], [], .yes⟩ := by
  rw [run, falsePositive, detach]
  rfl

theorem forbidden_copy (t : TableState) (head : Nat × Node) (tail : Chain) :
    run copyBox t (head :: tail) = .fault := by
  rw [run, copyBox, detach, block, enterPresent]
  rfl

theorem false_success (t : TableState) (head : Nat × Node) (tail : Chain) :
    maskFailure finalSteps (restored head tail ⟨t, .error (), [1]⟩) =
      .done ⟨.original, t, head :: tail, [.temporary], [], [1], .yes⟩ := by
  rw [maskFailure, enterError, restoreHead]
  rfl

theorem missing_drop (t : TableState) (n : Node) :
    leakBox finalSteps (restored (1, n) [] ⟨t, .ok none, []⟩) = .fault := by
  rw [leakBox, enterOk, saveTail]
  rfl

run_cmd do
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``reinstalled
  checkNativeProofAxioms ``empty
  checkNativeProofAxioms ``nonempty
  checkNativeProofAxioms ``corresponds
  checkNativeProofAxioms ``correct
  checkNativeProofAxioms ``error_rollback
  checkNativeProofAxioms ``changed_empty_reply
  checkNativeProofAxioms ``forbidden_copy
  checkNativeProofAxioms ``false_success
  checkNativeProofAxioms ``missing_drop

end NativeProof.UndoCore
