import EditExecution

/-!
Writes call two helpers that also occur in public reads. Run their projected
Core expressions with each possible copy result. Only a result consistent
with the reservation may reach the continuation. A miss performs no
reservation. The table accessor's default is arbitrary.
-/
namespace NativeProof.EditLibrary
open GetAllocation SearchRead HistoryTable HistoryRun EditCore EditExecution

def reserve (n f : Nat) : Bool × List Nat :=
  if n < 2^64 then
    let r := ReadReserve.reserve n (RestoreClone.answer f)
    (r.1, List.replicate r.2 n)
  else (false, [])

theorem clone_eq (k : Bytes) (f : Nat) :
    RestoreClone.clone k f =
      (if (reserve k.length f).1 then some k else none, (reserve k.length f).2) := by
  unfold RestoreClone.clone reserve
  split <;> rfl

-- Reject missing, extra or misplaced copy events. A miss is the sole
-- successful path through the lookup without a value event.
def checkKey (f : Nat) : Run Bytes → Option (Option Bytes × List Nat)
  | (r, [.key n ok]) =>
    let c := reserve n f
    if ok = c.1 then some (r.toOption, c.2) else none
  | _ => none

abbrev Saved := Except Unit (Option Bytes) × List Nat

def checkSaved (f : Nat) : Run (Option Bytes) → Option Saved
  | (r, [.find _ _ none]) => some (r, [])
  | (r, [.find _ _ (some _), .value n ok]) =>
    let c := reserve n f
    if ok = c.1 then some (r, c.2) else none
  | _ => none

def key (k : Bytes) (f : Nat) :=
  checkKey f (copyKey k true) <|> checkKey f (copyKey k false)

def saved (b : Buckets) (fallback k : Bytes) (f : Nat) :=
  checkSaved f (copyValue (table b fallback) k true) <|>
    checkSaved f (copyValue (table b fallback) k false)

theorem key_result (k : Bytes) (f : Nat) :
    key k f = some (RestoreClone.clone k f) := by
  rw [clone_eq]
  cases ok : (reserve k.length f).1 <;> simp [key, copyKey, checkKey, ok, Except.toOption]

def expectedSaved (f : Nat) : Option Bytes → Saved
  | none => (.ok none, [])
  | some v =>
    let c := reserve v.length f
    (if c.1 then .ok (some v) else .error (), c.2)

private theorem selected (b : Buckets) (fallback k : Bytes) (f : Nat) :
    saved b fallback k f = some (expectedSaved f (first (b (bucket k)) k)) := by
  rw [← selection b fallback k]
  have lookup : (table b fallback).find ((table b fallback).bucket k) k = find (b (bucket k)) k := by
    simp [table]
  unfold saved copyValue
  rw [lookup]
  cases hit : find (b (bucket k)) k with
  | none => rfl
  | some i =>
    cases ok : (reserve ((table b fallback).bytes (bucket k).val i).length f).1 <;>
      simp [checkSaved, expectedSaved, show (table b fallback).bucket k = (bucket k).val from rfl, ok]

theorem saved_result (t : TableState) (fallback k : Bytes) (f : Nat) (valid : Sound t) :
    saved t.buckets fallback k f = some (expectedSaved f (contents t k)) := by
  rw [selected, contents, TableUpdates.view_eq _ valid.placed]

theorem key_call (s : State) (k : Bytes) (f : Nat) (next : Bool → Trace) :
    resolve s f (.key k next) =
      (key k f).bind (fun r => resume k r f (fun ok i => resolve s i (next ok))) := by
  rw [resolve, key_result]
  rfl

theorem saved_call (s : State) (fallback k : Bytes) (f : Nat)
    (next : Except Unit (Option Bytes) → Trace) (good : Good s) (valid : keyOK k) :
    resolve s f (.saved k next) =
      (saved s.table.buckets fallback k f).bind (fun r =>
        (resolve s (f - r.2.length) (next r.1)).map (EditCost.prepend r.2)) := by
  have view : SearchExecution.lookup s.table.buckets k = some (contents s.table k) :=
    TableUpdates.read_view _ _ good.1.placed (searchable good.1 valid)
  rw [resolve, view, saved_result _ _ _ _ good.1]
  cases contents s.table k with
  | none =>
    simp [expectedSaved]
    cases resolve s f (next (.ok none)) with
    | none => rfl
    | some r => simp [EditCost.prepend]
  | some xs =>
    cases ok : (reserve xs.length f).1 <;>
      simp [expectedSaved, resume, clone_eq, ok]

run_cmd do
  checkNativeProofAxioms ``clone_eq
  checkNativeProofAxioms ``key_result
  checkNativeProofAxioms ``saved_result
  checkNativeProofAxioms ``key_call
  checkNativeProofAxioms ``saved_call

end NativeProof.EditLibrary
