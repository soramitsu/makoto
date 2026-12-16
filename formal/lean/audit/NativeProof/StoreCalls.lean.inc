import EditLibrary
import ProjectedHistory

/-!
Attach executable callees at the copy and table mutation sites of put, delete and undo.
An outer none denotes an interpreter fault. Allocation refusal is a
returned result with an exact request prefix. A payload need only have
a representable length on input. The stronger bound for a saved value
comes from the history invariant.
-/
namespace NativeProof.StoreCalls
open GetAllocation (Bytes)
open HistoryTable HistoryRun HistoryOwnership HistorySequences HistoryCapacity
open EditExecution (resolve resume)

abbrev Method := Bytes → Nat → Option (Option Bytes × List Nat)

structure Methods where
  fromSlice : Method
  clone : Method
  copy : Method
  mutate : TableState → Bytes → Option Bytes → Bool → Option TableRun

structure Agrees (m : Methods) : Prop where
  fromSlice : ∀ k f, keyOK k → m.fromSlice k f = some (RestoreClone.clone k f)
  clone : ∀ k f, keyOK k → m.clone k f = some (RestoreClone.clone k f)
  copy : ∀ v f, v.length < 2^64 → m.copy v f = some (RestoreCopy.copy v f)
  mutate : ∀ t k v deny, Sound t → keyOK k → m.mutate t k v deny = update t k v deny

def fits : Option Bytes → Bool
  | none => true
  | some v => decide (v.length < 2^64)

def admissible : Command → Bool
  | .edit _ v => fits v
  | .undo => true

-- The public write can reach a table call only after acquiring the box.
-- Both continuations of the final table call just return a reply and
-- an ownership event, as proved by EditCore.control.
def write (m : Methods) (s : State) (f : Nat) : EditCore.Trace → EditCost.Output
  | .depth next => do
    let d ← EditHelpers.Depth.run EditHelpers.Depth.body s.stack
    write m s f (next d)
  | .key k next => do
    let r ← m.fromSlice k f
    resume k r f (fun ok i => write m s i (next ok))
  | .copy v next => do
    let r ← m.copy v f
    resume v r f (fun ok i => write m s i (next ok))
  | .saved k next => do
    let (r, calls) ← EditLibrary.saved s.table.buckets [] k f
    (write m s (f - calls.length) (next r)).map (EditCost.prepend calls)
  | .box _ next => (write m s (f - 1) (next (decide (f ≠ 1)))).map (EditCost.prepend [72])
  | .insert k v next => do
    let r ← m.mutate s.table k (some v) (decide (f = 1))
    (resolve { s with table := r.state } (f - r.calls.length) (next r.reply)).map (EditCost.prepend r.calls)
  | .remove k next => do
    let r ← m.mutate s.table k none (decide (f = 1))
    let .ok old := r.reply | failure
    (resolve { s with table := r.state } (f - r.calls.length) (next old)).map (EditCost.prepend r.calls)
  | .done r ev => resolve s f (.done r ev)
  | .fault => none

variable {m : Methods} (agree : Agrees m)
include agree in
private theorem convert (s : State) (k : Bytes) (valid : keyOK k) (f : Nat)
    (next : Bool → EditCore.Trace)
    (rest : ∀ ok i, write m s i (next ok) = resolve s i (next ok)) :
    write m s f (.key k next) = resolve s f (.key k next) := by
  rw [write, agree.fromSlice k f valid, resolve]
  simp only [Option.bind_eq_bind, Option.bind_some, rest]

include agree in
private theorem putBox (s : State) (k v : Bytes) (d f : Nat) (old : Option Bytes)
    (good : Good s) (valid : keyOK k) :
    write m s f (EditCore.putBox k v d old) = resolve s f (EditCore.putBox k v d old) := by
  rw [EditCore.putBox, write, resolve]
  split
  · rw [write, agree.mutate _ _ _ _ good.1 valid, resolve]
  · rw [EditCore.refused, write]

include agree in
private theorem prepareWrite (s : State) (k : Bytes) (v : Option Bytes) (d f : Nat)
    (good : Good s) (valid : keyOK k) (size : fits v = true) :
    write m s f (EditCore.prepared k v d) = resolve s f (EditCore.prepared k v d) := by
  cases v with
  | none =>
    rw [EditCore.prepared, EditCore.deleteBox, write, resolve]
    split
    · rw [write, agree.mutate _ _ _ _ good.1 valid, resolve]
      rfl
    · rw [EditCore.refused, write]
  | some v =>
    have bound : v.length < 2^64 := by simpa [fits] using size
    rw [EditCore.prepared, write, agree.copy v f bound, resolve]
    simp only [Option.bind_eq_bind, Option.bind_some]
    congr 1
    funext ok i
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, EditCore.refused, write]
    | true =>
      simp only [↓reduceIte]
      rw [write, EditLibrary.saved_call _ [] _ _ _ good valid]
      cases EditLibrary.saved s.table.buckets [] k i with
      | none => rfl
      | some r =>
        obtain ⟨result, calls⟩ := r
        cases result with
        | error => simp only [Option.bind_eq_bind, Option.bind_some, EditCore.refused, write]
        | ok old => simp only [Option.bind_eq_bind, Option.bind_some, putBox agree _ _ _ _ _ old good valid]

include agree in
theorem write_result (s : State) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (valid : keyOK k) (size : fits v = true) :
    write m s f (EditCore.start k v) = resolve s f (EditCore.start k v) := by
  rw [EditCore.control, EditCore.expected, write, resolve]
  congr 1
  funext cap
  cases cap with
  | none => simp only [EditCore.refused, write]
  | some d =>
    simp only [EditCore.withKeys]
    apply convert agree _ _ valid
    intro first i
    cases first with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, EditCore.refused, write]
    | true =>
      simp only [↓reduceIte]
      apply convert agree _ _ valid
      intro second j
      cases second with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, EditCore.refused, write]
      | true => exact prepareWrite agree s k v d j good valid size

-- The continuation after copying a saved value only performs a table
-- update or exits. Neither branch can start another copy.
def restore (m : Methods) (t : TableState) (f : Nat) : RestoreCore.Trace → Option TableRun
  | .clone k next => do
    let r ← m.clone k f
    RestoreExecution.resumeCopy k r f (fun ok i => restore m t i (next ok))
  | .copy v next => do
    let r ← m.copy v f
    RestoreExecution.resumeCopy v r f (fun ok i => restore m t i (next ok))
  | .insert k v next => do
    let r ← m.mutate t k (some v) (decide (f = 1))
    let saved := match r.reply with
      | .ok xs => xs
      | .error _ => none
    let out ← RestoreExecution.resolve r.state (f - r.calls.length) saved (next r.reply)
    return RestoreExecution.prepend r.calls out
  | .remove k next => do
    let r ← m.mutate t k none (decide (f = 1))
    let .ok xs := r.reply | failure
    let out ← RestoreExecution.resolve r.state (f - r.calls.length) xs (next xs)
    return RestoreExecution.prepend r.calls out
  | .done ok => RestoreExecution.resolve t f none (.done ok)
  | .fault => none

include agree in
theorem restore_result (t : TableState) (k : Bytes) (v : Option Bytes) (f : Nat)
    (sound : Sound t) (valid : keyOK k) (size : fits v = true) :
    restore m t f (RestoreCore.start k v) = RestoreExecution.execute t k v f := by
  rw [RestoreExecution.execute, RestoreCore.control, restore, agree.clone k f valid,
    RestoreExecution.resolve]
  simp only [Option.bind_eq_bind, Option.bind_some]
  congr 1
  funext ok i
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, restore]
  | true =>
    cases v with
    | none =>
      simp only [↓reduceIte]
      rw [restore, agree.mutate _ _ _ _ sound valid, RestoreExecution.resolve]
      rfl
    | some v =>
      have bound : v.length < 2^64 := by simpa [fits] using size
      simp only [↓reduceIte]
      rw [restore, agree.copy v i bound, RestoreExecution.resolve]
      simp only [Option.bind_eq_bind, Option.bind_some]
      congr 1
      funext copied j
      cases copied with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, restore]
      | true =>
        simp only [↓reduceIte]
        rw [restore, agree.mutate _ _ _ _ sound valid, RestoreExecution.resolve]
        rfl

def undo (m : Methods) (s : State) (l : Ledger) (f : Nat) : Option (Result × Ledger) :=
  (UndoCore.resolve (fun t k v => restore m t f (RestoreCore.start k v))
    (UndoCore.run UndoCore.body s.table l.live)).map (UndoCore.observe l)

include agree in
theorem undo_result (s : State) (l : Ledger) (f : Nat) (good : Good s)
    (bounds : ReachableBounds s) (owned : Balanced l s.stack) :
    undo m s l f = UndoCore.linked s l f := by
  rw [undo, UndoCore.linked]
  cases live : l.live with
  | nil => rw [UndoCore.empty, UndoCore.resolve, UndoCore.resolve]
  | cons head tail =>
    have stack := owned.nodes.symm
    rw [live, List.map_cons] at stack
    have chain := good.2
    rw [stack, stackOK] at chain
    have eligible := (undo_cost s good bounds).1
    simp only [HistoryFailure.Eligible, stack] at eligible
    have size : fits head.2.previous = true := by
      have saved := eligible.2.1
      cases h : head.2.previous with
      | none => rfl
      | some v =>
        rw [h, HistoryFailure.Sized] at saved
        exact decide_eq_true (Nat.lt_of_le_of_lt saved (by decide))
    rw [UndoCore.nonempty, UndoCore.resolve, UndoCore.resolve,
        restore_result agree _ _ _ _ good.1 chain.1 size]
    simp only [UndoCore.routine, UndoCore.resolve]

def step (m : Methods) (s : State) (l : Ledger) (cmd : Command) (f : Nat) :=
  match cmd with
  | .edit k v => (write m s f (EditCore.start k v)).bind (EditExecution.discharge l)
  | .undo => undo m s l f

def run (m : Methods) (s : State) (l : Ledger) :
    Attempts → Option (State × Ledger × List Reply × List (List Nat))
  | [] => some (s, l, [], [])
  | (cmd, f) :: xs => do
    let (r, next) ← step m s l cmd f
    let (last, ledger, replies, requests) ← run m r.state next xs
    return (last, ledger, r.reply :: replies, r.calls :: requests)

include agree in
theorem histories (s : State) (l : Ledger) (xs : Attempts)
    (good : Good s) (bounds : ReachableBounds s) (owned : Balanced l s.stack)
    (keys : legal xs) (sizes : xs.all (fun x => admissible x.1) = true) :
    run m s l xs = HistoryReplay.mixed s l xs := by
  induction xs generalizing s l with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨cmd, f⟩ := item
    have key : allowed cmd := keys _ (List.mem_cons_self ..)
    obtain ⟨size, more⟩ := Bool.and_eq_true _ _ |>.mp sizes
    have same : step m s l cmd f = HistoryReplay.step s l cmd f := by
      cases cmd with
      | undo => exact undo_result agree s l f good bounds owned
      | edit k v =>
        rw [step, HistoryReplay.step, EditExecution.linked, write_result agree _ _ _ _ good key size]
    obtain ⟨r, took, stable, _⟩ := execute_correct s cmd f good key
    have kept := preserve s cmd f r good key bounds took
    have balanced := balance _ _ _ _ owned (transfer _ _ _ _ good key took)
    have tail := ih _ _ stable kept balanced (fun x hx => keys x (List.mem_cons_of_mem _ hx)) more
    simp [run, HistoryReplay.mixed, same, HistoryReplay.step_eq _ _ _ _ good key owned, took, tail]

run_cmd do
  checkNativeProofAxioms ``write_result
  checkNativeProofAxioms ``restore_result
  checkNativeProofAxioms ``undo_result
  checkNativeProofAxioms ``histories

end NativeProof.StoreCalls
