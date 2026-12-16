import EditHelpers
import EditCost
import EditCore

/-!
Execute the write-side calls with the remaining one-based failure index.
The projected bodies determine the arguments, the return path and the
ownership event. Table and byte operations supply the actual answers.
-/
namespace NativeProof.EditExecution
open GetAllocation (Bytes)
open HistoryTable HistoryRun HistoryOwnership EditCore EditCost

def finish (s : State) (r : Reply) (effect : Event) : Output :=
  match effect with
  | .link n => some (⟨⟨s.table, n :: s.stack⟩, r, []⟩, effect)
  | .stay | .discard => some (⟨s, r, []⟩, effect)
  | .pop => none

-- A continuation may use the borrowed bytes on success only if the
-- returned copy matches them. Failure has no surviving destination.
def resume (input : Bytes) (copy : Option Bytes × List Nat) (f : Nat)
    (next : Bool → Nat → Output) : Output :=
  if copy.1 = none ∨ copy.1 = some input then
    (next copy.1.isSome (f - copy.2.length)).map (prepend copy.2)
  else none

def resolve (s : State) (f : Nat) : Trace → Output
  | .fault => none
  | .done reply effect => finish s reply effect
  | .depth next => do
    let result ← EditHelpers.Depth.run EditHelpers.Depth.body s.stack
    resolve s f (next result)
  | .key k next => resume k (RestoreClone.clone k f) f (fun ok i => resolve s i (next ok))
  | .copy v next => resume v (RestoreCopy.copy v f) f (fun ok i => resolve s i (next ok))
  | .saved k next => do
    let old ← SearchExecution.lookup s.table.buckets k
    match old with
    | none => resolve s f (next (.ok none))
    | some xs => resume xs (RestoreClone.clone xs f) f (fun ok i =>
        resolve s i (next (if ok then .ok (some xs) else .error ())))
  | .box _ next =>
    (resolve s (f - 1) (next (decide (f ≠ 1)))).map (prepend [72])
  | .insert k v next => do
    let r ← update s.table k (some v) (decide (f = 1))
    (resolve { s with table := r.state } (f - r.calls.length) (next r.reply)).map (prepend r.calls)
  | .remove k next => do
    let r ← update s.table k none (decide (f = 1))
    let .ok old := r.reply | failure
    (resolve { s with table := r.state } (f - r.calls.length) (next old)).map (prepend r.calls)

private theorem resume_paid (s : State) (input : Bytes) (c : Cost) (f : Nat)
    (next : Bool → Nat → Output) (failure : ∀ i, next false i = rejected s []) :
    resume input ((if RestoreCost.paid c f then some input else none), RestoreCost.asked c f)
      f next = pay s c f (next true) := by
  unfold resume pay
  cases ok : RestoreCost.paid c f with
  | false => simp [failure, rejected, prepend]
  | true =>
    have all : RestoreCost.asked c f = c.calls := by
      unfold RestoreCost.asked
      split
      · have pass : ¬ (0 < f ∧ f ≤ c.calls.length) := by
          intro hit
          simp [RestoreCost.paid, hit] at ok
        exact List.take_of_length_le (by omega)
      · rfl
    simp [all]

private theorem key_step (s : State) (k : Bytes) (f : Nat) (cont : Trace) :
    resolve s f (.key k (fun ok => if ok then cont else refused)) =
      pay s (bulk k) f (fun i => resolve s i cont) := by
  rw [resolve, RestoreClone.cloned, resume_paid _ _ _ _ _ (fun _ => rfl)]
  rfl

private theorem copy_step (s : State) (v : Bytes) (f : Nat) (cont : Trace) :
    resolve s f (.copy v (fun ok => if ok then cont else refused)) =
      pay s (pushBytes v.length).2 f (fun i => resolve s i cont) := by
  rw [resolve, RestoreCopy.copied, resume_paid _ _ _ _ _ (fun _ => rfl)]
  rfl

private theorem box_step (s : State) (n : Node) (f : Nat) (cont : Trace) :
    resolve s f (.box n (fun ok => if ok then cont else refused)) =
      pay s ⟨true, [72]⟩ f (fun i => resolve s i cont) := by
  rw [resolve]
  have valid : RestoreCost.paid ⟨true, [72]⟩ f = decide (f ≠ 1) := by
    cases f with
    | zero => rfl
    | succ n => cases n <;> simp [RestoreCost.paid]
  unfold pay
  rw [valid]
  by_cases hit : f = 1
  · subst f; rfl
  · simp [hit]

private theorem insert_step (s : State) (k v : Bytes) (f : Nat) (old : Option Bytes) :
    resolve s f (.insert k v (fun reply => match reply with
      | .ok _ => .done .put (.link ⟨k, old, depth s.stack⟩)
      | .error _ => .done .error .discard)) = commit s k (some v) old f := by
  rw [resolve, commit]
  cases update s.table k (some v) (decide (f = 1)) with
  | none => rfl
  | some r =>
    obtain ⟨t, reply, calls⟩ := r
    cases reply <;> simp [resolve, prepend, finish, finishEdit, response]

private theorem remove_step (s : State) (k : Bytes) (f : Nat) (saved : Option Bytes) :
    resolve s f (.remove k (fun old => .done (if old.isSome then .yes else .no)
      (.link ⟨k, old, depth s.stack⟩))) = commit s k none saved f := by
  rw [resolve, commit]
  cases done : update s.table k none (decide (f = 1)) with
  | none => rfl
  | some r =>
    obtain ⟨old, ok⟩ := RestoreExecution.remove_reply _ _ _ _ done
    obtain ⟨t, reply, calls⟩ := r
    cases ok
    simp [resolve, prepend, finish, finishEdit, response]

private theorem put_box (s : State) (k v : Bytes) (old : Option Bytes) (f : Nat) :
    resolve s f (putBox k v (depth s.stack) old) =
      pay s ⟨true, [72]⟩ f (commit s k (some v) old) := by
  unfold putBox
  rw [box_step]
  congr 1
  funext i
  exact insert_step s k v i old

private theorem delete_box (s : State) (k : Bytes) (f : Nat) (saved : Option Bytes) :
    resolve s f (deleteBox k (depth s.stack)) =
      pay s ⟨true, [72]⟩ f (commit s k none saved) := by
  rw [deleteBox, box_step]
  congr 1
  funext i
  exact remove_step s k i saved

def saveCost : Option Bytes → Cost
  | none => ⟨true, []⟩
  | some xs => bulk xs

private theorem save_step (s : State) (k v : Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) :
    resolve s f (.saved k (fun r => match r with
      | .ok old => putBox k v (depth s.stack) old
      | .error _ => refused)) =
      pay s (saveCost (contents s.table k)) f (fun n =>
        pay s ⟨true, [72]⟩ n (commit s k (some v) (contents s.table k))) := by
  have view : SearchExecution.lookup s.table.buckets k = some (contents s.table k) :=
    TableUpdates.read_view _ _ good.1.placed (searchable good.1 key)
  rw [resolve, view]
  cases contents s.table k with
  | none =>
    rw [saveCost, pay_empty]
    exact put_box s k v none f
  | some xs =>
    simp only [Option.bind_eq_bind, Option.bind_some, RestoreClone.cloned, saveCost]
    rw [resume_paid _ _ _ _ _ (fun _ => rfl)]
    congr 1
    funext n
    exact put_box s k v (some xs) n

theorem charges (s : State) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) :
    resolve s f (withKeys k v (depth s.stack)) =
      pay s (fees false k v (contents s.table k)) f (commit s k v (contents s.table k)) := by
  rw [withKeys, key_step]
  unfold fees
  simp only [Bool.false_eq_true, if_false, pay_charge]
  congr 1
  funext n
  rw [key_step]
  congr 1
  funext i
  cases v with
  | none =>
    simp only [prepared, pay_empty]
    exact delete_box s k i _
  | some data =>
    rw [prepared, copy_step]
    congr 1
    funext j
    have same := save_step s k data j good key
    cases h : contents s.table k <;> rw [h] at same <;> exact same

-- All traces admitted by the projected body take the depth test first.
-- The outer none would mean the depth helper itself failed to execute.
theorem resolved (s : State) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) :
    resolve s f (expected k v) =
      (execute s f (.edit k v)).map (fun r => (r, event s (.edit k v) f r.reply)) := by
  rw [expected, resolve, EditHelpers.Depth.correct s.stack good.2]
  by_cases room : depth s.stack < 2^64
  · rw [if_pos room]
    exact (charges s k v f good key).trans (correspondence s k v f good key room)
  · rw [if_neg room]
    have full := Nat.le_of_not_lt room
    simp [refused, resolve, finish, execute, full, event]

-- Run the projected push_node instructions on the actual live tokens
-- when the write commits. A discarded allocation consumes an identity
-- even though the previous live chain is unchanged.
def discharge (l : Ledger) (out : Result × Event) : Option (Result × Ledger) :=
  let (r, action) := out
  match action with
  | .link n => do
    let (t, next) ← EditHelpers.Link.run EditHelpers.Link.body r.state.table l n []
    return ({ r with state := { r.state with table := t } }, next)
  | .stay => some (r, l)
  | .discard => some (r, ⟨l.issued + 1, l.live, (l.issued + 1) :: l.released⟩)
  | .pop => none

def linked (s : State) (l : Ledger) (k : Bytes) (v : Option Bytes) (f : Nat) :
    Option (Result × Ledger) :=
  (resolve s f (EditCore.start k v)).bind (discharge l)

theorem corresponds (s : State) (l : Ledger) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) :
    linked s l k v f = (execute s f (.edit k v)).map
      (fun r => (r, advance l (event s (.edit k v) f r.reply))) := by
  rw [linked, control, resolved s k v f good key]
  cases execute s f (.edit k v) with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some, event]
    split
    · rfl
    split
    · split
      · rfl
      · simp [discharge, EditHelpers.Link.linked]
    · rfl

theorem failed (s : State) (l : Ledger) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) (r : Result) (next : Ledger)
    (run : linked s l k v f = some (r, next)) (err : r.reply = .error) :
    r.state = s ∧ next.live = l.live ∧
      next = if depth s.stack < 2^64 ∧ paid (fees false k v (contents s.table k)) f then
        advance l .discard else l := by
  obtain ⟨r', done, _, _, rollback, _⟩ := execute_correct s (.edit k v) f good key
  rw [corresponds _ _ _ _ _ good key, done] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
  refine ⟨rollback err, ?_⟩
  by_cases room : depth s.stack < 2^64
  · simp only [event, Nat.not_le.mpr room, if_false, room, true_and, err, if_true]
    split <;> exact ⟨rfl, rfl⟩
  · simp [event, Nat.le_of_not_lt room, room, advance]

run_cmd do
  checkNativeProofAxioms ``charges
  checkNativeProofAxioms ``resolved
  checkNativeProofAxioms ``corresponds
  checkNativeProofAxioms ``failed

end NativeProof.EditExecution
