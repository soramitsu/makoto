import RestoreCore
import RestoreClone
import RestoreCopy

/-!
Instantiate the call effects of the projected restore_into body. Refusals
can occur in the key clone, a subsequent byte push, or an insertion.
The old value in a successful TableRun is auxiliary information carried
by the table model. Only the success flag crosses the return to undo.
-/
namespace NativeProof.RestoreExecution
open GetAllocation HistoryTable HistoryRun
open RestoreCore (Trace)
open RestoreCost (paid asked)

def prepend (calls : List Nat) (r : TableRun) : TableRun :=
  { r with calls := calls ++ r.calls }

-- The projected continuation expects exactly the borrowed input bytes
-- when a clone or copy succeeds. Refuse to resume on a different payload.
def resumeCopy (input : Bytes) (result : Option Bytes × List Nat) (f : Nat)
    (next : Bool → Nat → Option TableRun) : Option TableRun :=
  if result.1 = none ∨ result.1 = some input then
    (next result.1.isSome (f - result.2.length)).map (prepend result.2)
  else none

-- The interpreter runs the continuation selected by each actual reply.
-- A removal returns the old vector, with no failure variant in Core.
def resolve (t : TableState) (f : Nat) (old : Option Bytes) : Trace → Option TableRun
  | .fault => none
  | .done ok => some ⟨t, if ok then .ok old else .error (), []⟩
  | .clone k next => resumeCopy k (RestoreClone.clone k f) f (fun ok n => resolve t n old (next ok))
  | .copy v next => resumeCopy v (RestoreCopy.copy v f) f (fun ok n => resolve t n old (next ok))
  | .insert k v next => do
    let r ← update t k (some v) (decide (f = 1))
    let saved := match r.reply with
      | .ok xs => xs
      | .error _ => none
    let out ← resolve r.state (f - r.calls.length) saved (next r.reply)
    return prepend r.calls out
  | .remove k next => do
    let r ← update t k none (decide (f = 1))
    let .ok xs := r.reply | failure
    let out ← resolve r.state (f - r.calls.length) xs (next xs)
    return prepend r.calls out

def execute (t : TableState) (k : Bytes) (v : Option Bytes) (f : Nat) : Option TableRun :=
  resolve t f none (RestoreCore.start k v)

-- The first call of restore can be answered using the concrete bytes
-- and the modeled 64-bit reserve and copy, for every valid saved key.
theorem firstClone (t : TableState) (k : Bytes) (v : Option Bytes) (f : Nat) (key : keyOK k) :
    ∃ src next result, ByteCopy.values src = k ∧ src.length < 2^64 ∧
      RestoreCore.start k v = .clone k next ∧ RestoreClone.physical src f = some result ∧
      execute t k v f = resumeCopy k result f (fun ok n => resolve t n none (next ok)) := by
  obtain ⟨src, values, bound, cloned⟩ := RestoreClone.fromKey k f key
  rw [execute, RestoreCore.control, resolve]
  exact ⟨src, _, _, values, bound, rfl, cloned, rfl⟩

-- Removal never takes the failed insertion branch, even on inputs
-- where an earlier lookup or bounds test could have failed.
theorem remove_reply (t : TableState) (k : Bytes) (deny : Bool)
    (r : TableRun) (done : update t k none deny = some r) : ∃ xs, r.reply = .ok xs := by
  simp only [update, Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨_, _, ⟨table, reply⟩, write, eq⟩ := done
  cases Option.some.inj eq
  simp only [TableUpdates.write, Option.bind_eq_bind, Option.bind_eq_some_iff] at write
  obtain ⟨i, _, branch⟩ := write
  split at branch
  · obtain ⟨pos, _, result⟩ := Option.bind_eq_some_iff.mp branch
    cases pos with
    | none =>
      simp at result
      obtain ⟨_, rfl⟩ := result
      exact ⟨_, rfl⟩
    | some j =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨_, _, _, rfl⟩ := result
      exact ⟨_, rfl⟩
  · contradiction

theorem removal (t : TableState) (k : Bytes) (f : Nat) :
    resolve t f none (.remove k (fun _ => .done true)) = update t k none (decide (f = 1)) := by
  rw [resolve]
  cases done : update t k none (decide (f = 1)) with
  | none => rfl
  | some r =>
    obtain ⟨xs, reply⟩ := remove_reply _ _ _ _ done
    obtain ⟨t', status, calls⟩ := r
    cases reply
    simp [resolve, prepend]

theorem insertion (t : TableState) (k v : Bytes) (f : Nat) :
    resolve t f none (.insert k v (fun r => match r with
      | .ok _ => .done true
      | .error _ => .done false)) = update t k (some v) (decide (f = 1)) := by
  rw [resolve]
  cases update t k (some v) (decide (f = 1)) with
  | none => rfl
  | some r =>
    obtain ⟨t', status, calls⟩ := r
    cases status <;> simp [resolve, prepend]

private theorem charge_step (t : TableState) (c : Cost) (input : Bytes) (f : Nat) (cont : Trace) :
    resumeCopy input ((if paid c f then some input else none), asked c f) f
      (fun ok n => resolve t n none (if ok then cont else .done false)) =
      RestoreCost.prefix t c f (fun n => resolve t n none cont) := by
  unfold resumeCopy RestoreCost.prefix
  cases status : paid c f with
  | false => simp [resolve, prepend]
  | true =>
    have all : asked c f = c.calls := by
      unfold asked
      split
      · have no : ¬ (0 < f ∧ f ≤ c.calls.length) := by
          intro hit
          simp [paid, hit] at status
        exact List.take_of_length_le (by omega)
      · rfl
    simp [all]
    rfl

theorem agrees (t : TableState) (k : Bytes) (v : Option Bytes) (f : Nat) :
    execute t k v f = prepare t k v (fees true k v none) f := by
  rw [execute, RestoreCore.control, resolve, RestoreClone.cloned]
  cases v with
  | none =>
    rw [charge_step]
    change RestoreCost.prefix t (bulk k) f _ =
      prepare t k none (charge (bulk k) ⟨true, []⟩) f
    rw [RestoreCost.splitBill]
    congr 1
    funext n
    rw [removal]
    simp [RestoreCost.prefix, paid]
  | some v =>
    rw [charge_step]
    change RestoreCost.prefix t (bulk k) f _ =
      prepare t k (some v) (charge (bulk k) (pushBytes v.length).2) f
    rw [RestoreCost.splitBill]
    congr 1
    funext n
    rw [resolve, RestoreCopy.copied, charge_step]
    congr 1
    funext m
    exact insertion t k v m

theorem rejectChangedBytes (input bad : Bytes) (calls : List Nat) (f : Nat)
    (next : Bool → Nat → Option TableRun) (different : bad ≠ input) :
    resumeCopy input (some bad, calls) f next = none := by
  simp [resumeCopy, different]

run_cmd do
  checkNativeProofAxioms ``firstClone
  checkNativeProofAxioms ``rejectChangedBytes
  checkNativeProofAxioms ``remove_reply
  checkNativeProofAxioms ``removal
  checkNativeProofAxioms ``insertion
  checkNativeProofAxioms ``agrees

end NativeProof.RestoreExecution

