import Lean

set_option maxHeartbeats 4000000

inductive Action where
  | fail | more | done
  deriving DecidableEq

/-- Decisions from the 99 linked words, including all 256 octets at each index. -/
def machineAction (i b : Nat) : Action := match i with
-- NATIVE_DIGITS
  | _ => .fail

def sourceAction (i b : Nat) : Action :=
  if i=9 ∧ b≠1 then .fail
  else if b<128 then (if i≠0 ∧ b%128=0 then .fail else .done)
  else .more

theorem allActions : ∀ (i : Fin 10) (b : Fin 256),
    machineAction i b = sourceAction i b := by decide +kernel

-- The byte load, read bounds, assembly of retained low bits and the returned
-- {tag,value,next} fields of every digit transition are checked by the lifter.
def scan (act : Nat → Nat → Action) (input : Nat → Fin 256) (at_ end_ : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, i, acc =>
    if at_+i < end_ then
      let byte := (input (at_+i)).val
      let value := acc + (byte%128)*128^i
      match act i byte with
      | .fail => none
      | .more => scan act input at_ end_ fuel (i+1) value
      | .done => some (value, at_+i+1)
    else none

theorem scanned (input : Nat → Fin 256) (at_ end_ fuel i acc : Nat) (h : i+fuel ≤ 10) :
    scan machineAction input at_ end_ fuel i acc = scan sourceAction input at_ end_ fuel i acc := by
  induction fuel generalizing i acc with
  | zero => rfl
  | succ fuel ih =>
    have thisDigit := allActions ⟨i,by omega⟩ (input (at_+i))
    simp only [scan,thisDigit]
    by_cases valid : at_+i < end_
    · simp only [valid,if_true]
      split <;> first | rfl | apply ih; omega
    · simp [valid]

theorem compact (input : Nat → Fin 256) (at_ end_ len : Nat) :
    (if at_>end_ ∨ end_>len ∨ at_=end_ then none else scan machineAction input at_ end_ 10 0 0) =
    (if end_>len ∨ at_>end_ then none else scan sourceAction input at_ end_ 10 0 0) := by
  by_cases invalid : end_>len ∨ at_>end_
  · have h : at_>end_ ∨ end_>len ∨ at_=end_ := by omega
    simp [invalid,h]
  · simp only [invalid,if_false]
    by_cases empty : at_=end_
    · simp [empty, scan]
    · have h : ¬ (at_>end_ ∨ end_>len ∨ at_=end_) := by omega
      simp only [h,if_false]
      apply scanned
      omega

-- At the next cutpoint the native equality check is sufficient: successful
-- byte loads keep the cursor <= end and the checked usize addition cannot wrap.
theorem load_bounds (at_ i end_ len : Nat) (fit : at_+i ≤ end_) (more : at_+i ≠ end_)
    (hl : end_ ≤ len) (hw : len < 2^64) :
    at_+i < len ∧ at_+i+1 ≤ end_ ∧ at_+i+1 < 2^64 := by omega
