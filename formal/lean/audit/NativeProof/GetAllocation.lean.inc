namespace NativeProof.GetAllocation

abbrev Bytes := List Int

-- Model the two pure callees and stored bytes without assuming a successful
-- lookup or a particular hash. The table proofs establish index validity and
-- the relation between the selected entry and the logical map.
structure Table where
  bucket : Bytes → Nat
  find : Nat → Bytes → Option Nat
  bytes : Nat → Nat → Bytes

inductive Event where
  | key (length : Nat) (ok : Bool)
  | find (bucket : Nat) (input : Bytes) (index : Option Nat)
  | value (length : Nat) (ok : Bool)

abbrev Run (α : Type) := Except Unit α × List Event

def copyKey (input : Bytes) (key : Bool) : Run Bytes := @copyKey@
def copyValue (table : Table) (input : Bytes) (value : Bool) : Run (Option Bytes) := @copyValue@
def read (table : Table) (input : Bytes) (key value : Bool) : Run (Option Bytes) := @read@

def failed : Event → Bool
  | .key _ ok | .value _ ok => !ok
  | .find .. => false

def expected (table : Table) (input : Bytes) (key value : Bool) : Run (Option Bytes) :=
  if key then
    let b := table.bucket input
    match table.find b input with
    | none => (.ok none, [.key input.length true, .find b input none])
    | some i =>
      let bytes := table.bytes b i
      (if value then .ok (some bytes) else .error (),
        [.key input.length true, .find b input (some i), .value bytes.length value])
  else (.error (), [.key input.length false])

theorem trace (table : Table) (input : Bytes) (key value : Bool) :
    read table input key value = expected table input key value := by
  cases key <;> cases value <;> cases h : table.find (table.bucket input) input <;>
    simp [read, copyKey, copyValue, expected, h]

theorem errorExactlyOnFailure (table : Table) (input : Bytes) (key value : Bool) :
    (read table input key value).1 = .error () ↔
      (read table input key value).2.any failed = true := by
  rw [trace]
  cases key <;> cases value <;> cases h : table.find (table.bucket input) input <;>
    simp [expected, failed, h]

-- A successful call reports a miss exactly when search did. A hit returns
-- all the bytes selected at that bucket and index, including an empty value.
theorem returnedBytes (table : Table) (input : Bytes) (key value : Bool)
    (result : Option Bytes) (ok : (read table input key value).1 = .ok result) :
    result = (table.find (table.bucket input) input).map (table.bytes (table.bucket input)) := by
  rw [trace] at ok
  cases key <;> cases value <;> cases h : table.find (table.bucket input) input <;>
    simp [expected, h] at ok ⊢ <;> exact ok.symm

private def badKey (input : Bytes) (key : Bool) : Run Bytes := @badKey@
private def badValue (table : Table) (input : Bytes) (value : Bool) : Run (Option Bytes) := @badValue@
private def falseMiss (table : Table) (input : Bytes) (value : Bool) : Run (Option Bytes) := @falseMiss@

theorem invertedGuards (table : Table) (input : Bytes) (i : Nat)
    (hit : table.find (table.bucket input) input = some i) :
    (badKey input true).1 = .error () ∧
    (badValue table input true).1 = .error () := by
  simp [badKey, badValue, hit]

theorem hitLost (table : Table) (input : Bytes) (i : Nat)
    (hit : table.find (table.bucket input) input = some i) :
    (falseMiss table input true).2 = (copyValue table input true).2 ∧
    (falseMiss table input true).1 = .ok none ∧
    (falseMiss table input true).1 ≠ (copyValue table input true).1 := by
  simp [falseMiss, copyValue, hit]

run_cmd do
  checkNativeProofAxioms ``trace
  checkNativeProofAxioms ``errorExactlyOnFailure
  checkNativeProofAxioms ``returnedBytes
  checkNativeProofAxioms ``invertedGuards
  checkNativeProofAxioms ``hitLost

end NativeProof.GetAllocation
