import HistoryTable

/-!
Public writes and undo. Every invocation uses a fresh one-based allocation
failure index (zero grants every request). A failed preparation exits before
the table call. A refused table growth returns the actual table result.
-/
namespace NativeProof.HistoryRun
open GetAllocation HistoryTable

structure Node where
  key : Bytes
  previous : Option Bytes
  depth : Nat
  deriving DecidableEq

abbrev Stack := List Node

def depth : Stack → Nat
  | [] => 0
  | n :: _ => n.depth + 1

-- Non-consecutive depths are legal for a pre-existing chain.
def stackOK : Stack → Prop
  | [] => True
  | n :: ns => keyOK n.key ∧ n.depth < 2 ^ 64 ∧ depth ns ≤ n.depth ∧ stackOK ns

structure State where
  table : TableState
  stack : Stack

def start : State := ⟨initial, []⟩

def Good (s : State) : Prop := Sound s.table ∧ stackOK s.stack

theorem start_good : Good start := ⟨initial_sound, trivial⟩

inductive Command where
  | edit (k : Bytes) (data : Option Bytes)
  | undo
  deriving DecidableEq

def allowed : Command → Prop
  | .edit k _ => keyOK k
  | .undo => True

inductive Reply where
  | put | yes | no | error
  deriving DecidableEq

structure Result where
  state : State
  reply : Reply
  calls : List Nat

def response (data old : Option Bytes) : Reply :=
  if data.isSome then .put else if old.isSome then .yes else .no

-- Keep the requests already made if a later size check fails.
structure Cost where
  ok : Bool
  calls : List Nat

def charge (a b : Cost) : Cost := if a.ok then ⟨b.ok, a.calls ++ b.calls⟩ else a

def bulk (xs : Bytes) : Cost :=
  let (ok, n) := ReadReserve.cost xs.length (some 0)
  ⟨ok, List.replicate n xs.length⟩

def pushBytes : Nat → Nat × Cost
  | 0 => (0, ⟨true, []⟩)
  | i + 1 =>
    let (cap, prev) := pushBytes i
    if prev.ok then
      match WideReserve.interpPlan i cap 1 1 with
      | .fits => (cap, prev)
      | .refuse => (cap, ⟨false, prev.calls⟩)
      | .request n => (n, ⟨true, prev.calls ++ [n]⟩)
    else (cap, prev)

def fees (undo : Bool) (k : Bytes) (data old : Option Bytes) : Cost :=
  let key := bulk k
  let value := match data with
    | none => Cost.mk true []
    | some xs => (pushBytes xs.length).2
  if undo then charge key value
  else
    let saved := match data, old with
      | some _, some xs => bulk xs
      | _, _ => Cost.mk true []
    charge key (charge key (charge value (charge saved ⟨true, [72]⟩)))

def prepare (t : TableState) (k : Bytes) (v : Option Bytes) (bill : Cost) (fault : Nat) :
    Option TableRun :=
  if 0 < fault ∧ fault ≤ bill.calls.length then
    some ⟨t, .error (), bill.calls.take fault⟩
  else if !bill.ok then some ⟨t, .error (), bill.calls⟩
  else do
    let r ← update t k v (decide (fault = bill.calls.length + 1))
    return { r with calls := bill.calls ++ r.calls }

theorem denied_prefix (t : TableState) (k : Bytes) (v : Option Bytes) (bill : Cost)
    (fault : Nat) (lo : 0 < fault) (hi : fault ≤ bill.calls.length) :
    prepare t k v bill fault = some ⟨t, .error (), bill.calls.take fault⟩ ∧
    (bill.calls.take fault).length = fault := by
  simp [prepare, lo, hi, Nat.min_eq_left hi]

theorem prepare_sound (t : TableState) (k : Bytes) (v : Option Bytes) (bill : Cost) (fault : Nat)
    (good : Sound t) (key : keyOK k) :
    ∃ r, prepare t k v bill fault = some r ∧ Outcome t k v r := by
  unfold prepare
  split
  · exact ⟨_, rfl, rfl⟩
  split
  · exact ⟨_, rfl, rfl⟩
  obtain ⟨r, run, spec⟩ := update_sound t k v (decide (fault = bill.calls.length + 1)) good key
  rw [run]
  exact ⟨_, rfl, spec⟩

-- The saved previous value for put comes from the earlier clone, while
-- deletion moves the old vector returned by removal into the node.
def finishEdit (s : State) (k : Bytes) (v saved : Option Bytes) (r : TableRun) : Result :=
  match r.reply with
  | .error _ => ⟨⟨r.state, s.stack⟩, .error, r.calls⟩
  | .ok old =>
    let prev := if v.isSome then saved else old
    let node := Node.mk k prev (depth s.stack)
    ⟨⟨r.state, node :: s.stack⟩, response v old, r.calls⟩

-- Undo detaches a node before restore_into. Only a successful restore
-- consumes the node. On failure reinstall the same head and its tail.
def finishUndo (node : Node) (tail : Stack) (r : TableRun) : Result :=
  match r.reply with
  | .error _ => ⟨⟨r.state, node :: tail⟩, .error, r.calls⟩
  | .ok _ => ⟨⟨r.state, tail⟩, .yes, r.calls⟩

def execute (s : State) (fault : Nat) : Command → Option Result
  | .edit k v => do
    if depth s.stack ≥ 2 ^ 64 then return ⟨s, .error, []⟩
    let saved ← if v.isSome then SearchExecution.lookup s.table.buckets k else some none
    let r ← prepare s.table k v (fees false k v saved) fault
    return finishEdit s k v saved r
  | .undo =>
    match s.stack with
    | [] => some ⟨s, .no, []⟩
    | head :: tail => do
      let r ← prepare s.table head.key head.previous (fees true head.key head.previous none) fault
      return finishUndo head tail r

theorem exhausted (s : State) (k : Bytes) (v : Option Bytes) (fault : Nat)
    (full : depth s.stack = 2 ^ 64) : execute s fault (.edit k v) = some ⟨s, .error, []⟩ := by
  simp [execute, full]

-- Abstract history stores complete prior maps, independently of the
-- implementation's per-key undo nodes and the physical order of entries.
def prior (m : Contents) : Stack → List Contents
  | [] => []
  | n :: tail =>
    let prev := HistoryTable.set m n.key n.previous
    prev :: prior prev tail

abbrev Model := Contents × List Contents

def model (s : State) : Model :=
  let m := contents s.table
  (m, prior m s.stack)

def accept (m : Model) : Command → Reply × Model
  | .edit k v => (response v (m.1 k), HistoryTable.set m.1 k v, m.1 :: m.2)
  | .undo =>
    match m.2 with
    | [] => (.no, m)
    | prev :: tail => (.yes, prev, tail)

def Correct (s : State) (cmd : Command) (r : Result) : Prop :=
  Good r.state ∧ (∀ i, s.table.capacity i ≤ r.state.table.capacity i) ∧
  (r.reply = .error → r.state = s) ∧
  (r.reply ≠ .error → (r.reply, model r.state) = accept (model s) cmd)

theorem rollback (s : State) (op : Command) (calls : List Nat) (good : Good s) :
    Correct s op ⟨s, .error, calls⟩ :=
  ⟨good, fun _ => Nat.le_refl _, fun _ => rfl, fun h => False.elim (h rfl)⟩

private theorem cancel (m : Contents) (k : Bytes) (v : Option Bytes) :
    HistoryTable.set (HistoryTable.set m k v) k (m k) = m := by
  funext q
  by_cases eq : q = k <;> simp [HistoryTable.set, eq]

theorem edit_correct (s : State) (k : Bytes) (v saved : Option Bytes) (r : TableRun)
    (good : Good s) (key : keyOK k) (room : depth s.stack < 2 ^ 64)
    (copied : v.isSome = true → saved = contents s.table k) (run : Outcome s.table k v r) :
    Correct s (.edit k v) (finishEdit s k v saved r) := by
  cases r with
  | mk next result calls =>
    cases result with
    | error err =>
      change next = s.table at run
      subst next
      exact rollback s _ calls good
    | ok old =>
      obtain ⟨sound, eq, changed, caps⟩ := run
      subst old
      have save : (if v.isSome then saved else contents s.table k) = contents s.table k := by
        split
        · exact copied (by assumption)
        · rfl
      simp only [finishEdit, save]
      refine ⟨⟨sound, key, room, Nat.le_refl _, good.2⟩, caps, ?_, ?_⟩
      · cases v <;> cases contents s.table k <;> simp [response]
      · intro _
        simp [model, accept, prior, changed, cancel]

theorem undo_correct (t : TableState) (head : Node) (tail : Stack) (r : TableRun)
    (good : Good ⟨t, head :: tail⟩) (run : Outcome t head.key head.previous r) :
    Correct ⟨t, head :: tail⟩ .undo (finishUndo head tail r) := by
  cases r with
  | mk next result calls =>
    cases result with
    | error err =>
      change next = t at run
      subst next
      exact rollback _ _ calls good
    | ok old =>
      obtain ⟨sound, _, changed, caps⟩ := run
      refine ⟨⟨sound, good.2.2.2.2⟩, caps, by simp [finishUndo], ?_⟩
      intro _
      simp [finishUndo, model, accept, prior, changed]

theorem execute_correct (s : State) (cmd : Command) (fault : Nat) (good : Good s)
    (legal : allowed cmd) : ∃ r, execute s fault cmd = some r ∧ Correct s cmd r := by
  cases cmd with
  | edit k v =>
    by_cases full : depth s.stack ≥ 2 ^ 64
    · exact ⟨_, by simp [execute, full], rollback s _ [] good⟩
    let saved := if v.isSome then contents s.table k else none
    obtain ⟨r, run, outcome⟩ := prepare_sound s.table k v (fees false k v saved) fault good.1 legal
    refine ⟨finishEdit s k v saved r, ?_, edit_correct _ _ _ _ _ good legal
      (Nat.lt_of_not_ge full) (fun h => if_pos h) outcome⟩
    have read := TableUpdates.read_view _ k good.1.placed (searchable good.1 legal)
    cases v <;> simp [saved, contents] at run ⊢ <;> simp [execute, full, read, run]
  | undo =>
    obtain ⟨t, stack⟩ := s
    cases stack with
    | nil =>
      refine ⟨_, rfl, good, fun _ => Nat.le_refl _, ?_, ?_⟩
      · simp
      · exact fun _ => rfl
    | cons head tail =>
      obtain ⟨r, run, outcome⟩ := prepare_sound t head.key head.previous
        (fees true head.key head.previous none) fault good.1 good.2.1
      exact ⟨_, by simp [execute, run], undo_correct _ _ _ _ good outcome⟩

run_cmd do
  checkNativeProofAxioms ``start_good
  checkNativeProofAxioms ``denied_prefix
  checkNativeProofAxioms ``prepare_sound
  checkNativeProofAxioms ``exhausted
  checkNativeProofAxioms ``rollback
  checkNativeProofAxioms ``edit_correct
  checkNativeProofAxioms ``undo_correct
  checkNativeProofAxioms ``execute_correct

end NativeProof.HistoryRun
