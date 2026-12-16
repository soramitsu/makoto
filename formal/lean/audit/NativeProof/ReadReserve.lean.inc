import GetAllocation
import audit.NativeProof.ByteReserve

namespace NativeProof.ReadReserve

open GetAllocation ByteReserve

-- The two copy destinations are fresh, empty byte vectors. The machine
-- word conversion must preserve the entire measured slice length.
def reserve (n : Nat) (answer : Option Nat) : Bool × Nat :=
  let r := native ⟨none, 0, []⟩ (BitVec.ofNat 64 n) answer
  (r.ok, r.attempts)

def cost (n : Nat) (answer : Option Nat) : Bool × Nat :=
  if n = 0 then (true, 0)
  else if n ≤ limit then (answer.isSome, 1)
  else (false, 0)

theorem fresh (n : Nat) (answer : Option Nat) (fits : n < 2 ^ 64) :
    reserve n answer = cost n answer := by
  have valid : (Block.mk none 0 []).valid := by simp [Block.valid]
  have agree := congrArg (fun r => (r.ok, r.attempts))
    (refinement valid (BitVec.ofNat 64 n) answer).2
  change reserve n answer = _ at agree
  rw [agree]
  by_cases empty : n = 0
  · subst n
    rfl
  by_cases allowed : n ≤ limit <;> cases answer <;>
    simp [cost, interp, interpPlan, checkedAdd, Block.view, Nat.mod_eq_of_lt fits, fits, empty, allowed]

-- Index answers by real allocator attempts, starting at zero. Reject
-- inconsistent projected flags. A search consumes no allocator answer.
abbrev Answers := Nat → Option Nat

def replay (answers : Answers) (used : Nat) : List Event → Option Nat
  | [] => some used
  | .find .. :: rest => replay answers used rest
  | .key n ok :: rest | .value n ok :: rest =>
    let r := reserve n (answers used)
    if ok = r.1 then replay answers (used + r.2) rest else none

abbrev Observation := Except Unit (Option Bytes) × Nat

def execute (t : Table) (input : Bytes) (answers : Answers) (key value : Bool) :
    Option Observation :=
  let run := read t input key value
  (replay answers 0 run.2).map (fun attempts => (run.1, attempts))

def outcome (t : Table) (input : Bytes) (answers : Answers) : Observation :=
  let k := cost input.length (answers 0)
  if k.1 then
    let b := t.bucket input
    match t.find b input with
    | none => (.ok none, k.2)
    | some i =>
      let bytes := t.bytes b i
      let v := cost bytes.length (answers k.2)
      (if v.1 then .ok (some bytes) else .error (), k.2 + v.2)
  else (.error (), k.2)

-- There is an executable trace, and every executable trace agrees on the
-- exact result and count. A failed key or a miss incurs no value cost.
theorem composition (t : Table) (input : Bytes) (answers : Answers) (result : Observation)
    (keyFits : input.length < 2 ^ 64)
    (valueFits : ∀ i, t.find (t.bucket input) input = some i →
      (t.bytes (t.bucket input) i).length < 2 ^ 64) :
    (∃ key value, execute t input answers key value = some result) ↔
      outcome t input answers = result := by
  cases hk : cost input.length (answers 0) with
  | mk k used =>
    cases hit : t.find (t.bucket input) input with
    | none =>
      cases k <;> simp [Bool.exists_bool, execute, trace, expected, replay, outcome,
        hit, fresh _ _ keyFits, hk]
    | some i =>
      cases hv : cost (t.bytes (t.bucket input) i).length (answers used) with
      | mk v count =>
        cases k <;> cases v <;>
          simp [Bool.exists_bool, execute, trace, expected, replay, outcome, hit,
            fresh _ _ keyFits, fresh _ _ (valueFits i hit), hk, hv]

run_cmd do
  checkNativeProofAxioms ``fresh
  checkNativeProofAxioms ``composition

end NativeProof.ReadReserve
