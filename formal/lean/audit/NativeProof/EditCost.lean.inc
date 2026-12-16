import HistoryOwnership
import RestoreCost

/-!
Each write phase either adds its requests to the continuation or stops
before a history box is owned. The final table call can still fail after
a box has been allocated, in which case the box must be discarded.
-/
namespace NativeProof.EditCost
open GetAllocation (Bytes)
open HistoryTable HistoryRun HistoryOwnership

abbrev Output := Option (Result × Event)

def prepend (calls : List Nat) (out : Result × Event) : Result × Event :=
  ({ out.1 with calls := calls ++ out.1.calls }, out.2)

def rejected (s : State) (calls : List Nat) : Output :=
  some (⟨s, .error, calls⟩, .stay)

def pay (s : State) (c : Cost) (f : Nat) (next : Nat → Output) : Output :=
  if RestoreCost.paid c f then (next (f - c.calls.length)).map (prepend c.calls)
  else rejected s (RestoreCost.asked c f)

theorem pay_charge (s : State) (a b : Cost) (f : Nat) (next : Nat → Output) :
    pay s (charge a b) f next = pay s a f (fun n => pay s b n next) := by
  simp only [pay, RestoreCost.paidCharge, RestoreCost.askedCharge]
  cases first : RestoreCost.paid a f with
  | false => rfl
  | true =>
    have ok : a.ok = true := (Bool.and_eq_true_iff.mp first).1
    cases RestoreCost.paid b (f - a.calls.length) with
    | false => rfl
    | true =>
      simp [charge, ok, Nat.sub_sub]
      congr 1
      funext out
      simp [prepend]

theorem pay_empty (s : State) (f : Nat) (next : Nat → Output) :
    pay s ⟨true, []⟩ f next = next f := by
  have paid : RestoreCost.paid ⟨true, []⟩ f = true := by cases f <;> rfl
  simp only [pay, if_pos paid, List.length_nil, Nat.sub_zero]
  cases next f <;> rfl

def commit (s : State) (k : Bytes) (v saved : Option Bytes) (f : Nat) : Output :=
  (update s.table k v (decide (f = 1))).map fun r =>
    (finishEdit s k v saved r, match r.reply with
      | .error _ => .discard
      | .ok old => .link ⟨k, if v.isSome then saved else old, depth s.stack⟩)

-- A put saves the result of the earlier lookup. A deletion skips that
-- lookup and takes the old value directly from the table reply.
private theorem prepareEdit (s : State) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) (room : depth s.stack < 2 ^ 64) :
    execute s f (.edit k v) =
      (prepare s.table k v (fees false k v (contents s.table k)) f).map
        (finishEdit s k v (contents s.table k)) := by
  have read : SearchExecution.lookup s.table.buckets k = some (contents s.table k) :=
    TableUpdates.read_view _ k good.1.placed (searchable good.1 key)
  obtain ⟨r, ran, _⟩ :=
    prepare_sound s.table k v (fees false k v (contents s.table k)) f good.1 key
  rw [ran]
  cases v with
  | some xs => simp [execute, Nat.not_le.mpr room, read, ran]
  | none =>
    change prepare s.table k none (fees false k none none) f = some r at ran
    simp [execute, Nat.not_le.mpr room, ran]
    cases r with
    | mk state reply calls => cases reply <;> rfl

theorem correspondence (s : State) (k : Bytes) (v : Option Bytes) (f : Nat)
    (good : Good s) (key : keyOK k) (room : depth s.stack < 2 ^ 64) :
    pay s (fees false k v (contents s.table k)) f (commit s k v (contents s.table k)) =
      (execute s f (.edit k v)).map (fun r => (r, event s (.edit k v) f r.reply)) := by
  rw [prepareEdit s k v f good key room, RestoreCost.preparePrefix]
  simp only [pay, RestoreCost.prefix, event, Nat.not_le.mpr room, if_false,
    show HistoryOwnership.paid = RestoreCost.paid from rfl]
  cases RestoreCost.paid (fees false k v (contents s.table k)) f with
  | false => rfl
  | true =>
    generalize f - (fees false k v (contents s.table k)).calls.length = n
    obtain ⟨⟨t, reply, calls⟩, ran, ok⟩ := update_sound s.table k v (decide (n = 1)) good.1 key
    simp only [if_true, commit, ran, Option.map_some]
    cases reply with
    | error _ => rfl
    | ok old =>
      obtain ⟨_, rfl, _⟩ := ok
      have success : response v (contents s.table k) ≠ .error := by
        cases v <;> cases contents s.table k <;> simp [response]
      simp [finishEdit, prepend, success]

run_cmd do
  checkNativeProofAxioms ``pay_charge
  checkNativeProofAxioms ``pay_empty
  checkNativeProofAxioms ``correspondence

end NativeProof.EditCost
