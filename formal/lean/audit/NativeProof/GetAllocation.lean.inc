namespace NativeProof.GetAllocation
inductive Event where
  | key (ok : Bool)
  | find (found : Bool)
  | value (ok : Bool)
deriving DecidableEq

abbrev Run := Bool × List Event

-- First component is the outer Result tag (true for Ok).
def copyKey (key : Bool) : Run := @copyKey@
def copyValue (hit value : Bool) : Run := @copyValue@
def read (key hit value : Bool) : Run := @read@

def failed : Event → Bool
  | .key ok | .value ok => !ok
  | .find _ => false

-- A failed key copy stops the read. A miss returns without reserving
-- value storage. A hit reaches precisely one further reservation.
theorem trace (key hit value : Bool) :
    read key hit value =
      if key then
        if hit then (value, [.key true, .find true, .value value])
        else (true, [.key true, .find false])
      else (false, [.key false]) := by
  cases key <;> cases hit <;> cases value <;> decide

theorem errorExactlyOnFailure (key hit value : Bool) :
    (read key hit value).1 = false ↔ (read key hit value).2.any failed = true := by
  rw [trace]
  cases key <;> cases hit <;> cases value <;> decide

private def badKey (key : Bool) : Run := @badKey@
private def badValue (hit value : Bool) : Run := @badValue@

theorem invertedGuards :
    badKey true = (false, [.key true]) ∧
    badValue true true = (false, [.find true, .value true]) := by decide

run_cmd do
  checkNativeProofAxioms ``trace
  checkNativeProofAxioms ``errorExactlyOnFailure
  checkNativeProofAxioms ``invertedGuards
end NativeProof.GetAllocation
