import EffectA32

/-! Separate the abstract request theorem from the two runtime profiles.
    Only the clamped implementation handles the sign-fill loop at every
    shift amount. The concrete User-mode constraint stub supplies NONE.
    This fails the precondition of ALUExceptionReturn. -/
namespace NiuePay.EffectA32
set_option autoImplicit false
noncomputable section

theorem fill_index (width amount j : Nat) (low : 0 < j) (high : j ≤ min amount width) :
    j ≤ width ∧ width - j < width := by omega

theorem filled (width amount i : Nat) (inside : i < width) :
    (∃ j, 0 < j ∧ j ≤ min amount width ∧ i = width - j) ↔ width ≤ i + amount := by
  constructor
  · rintro ⟨j,_,_,_⟩
    omega
  · intro h
    exact ⟨width-i,by omega,by omega,by omega⟩

def signFill {w : Nat} (x : BitVec w) (n i : Nat) : Bool :=
  if x.getLsbD (w-1) && decide (w ≤ i + min n w) then true
  else x.getLsbD (i + min n w)

theorem clamped {w : Nat} (x : BitVec w) (n i : Nat) (inside : i < w) :
    signFill x n i = x.getLsbD (min (i+n) (w-1)) := by
  unfold signFill
  by_cases h : w ≤ i+n
  · have tail : w ≤ i + min n w := by omega
    have outside : x.getLsbD (i + min n w) = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD,getElem?_def]
      simp [show ¬ i + min n w < w by omega]
    rw [Nat.min_eq_right (show w-1 ≤ i+n by omega),outside]
    simp [tail]
  · have before : ¬ w ≤ i+n := h
    rw [Nat.min_eq_left (show i+n ≤ w-1 by omega),Nat.min_eq_left (show n ≤ w by omega)]
    simp [before]

theorem original_index (width amount j : Nat)
    (inScope : amount ≤ width) (low : 0 < j) (high : j ≤ amount) :
    width - j < width ∧ (width : Int) - 1 - j + 1 = ↑(width-j) := by omega

def overshift : Event Nat → Bool
  | .request x t n _ => t == 2 && decide (n > 32) && x.testBit 31
  | _ => false

def exceptionRequest : Event Nat → Bool
  | .exception _ => true
  | _ => false

structure UserState where
  regs : Nat → BitVec 32
  flags : Nat → Bool
  pc : BitVec 32
  thumb : Bool

inductive UserOutcome where
  | outside
  | blockedASR
  | blockedConstraint
  | returned (events : List (Event Nat)) (post : UserState)

/-- Visible User-mode projection. For an A32 branch to an even address
    the implementation chooses false for A32FORCEALIGNPC. -/
def user (patched : Bool) (i : Input) : Option (List (Event Nat) × Frame) → UserOutcome
  | none => .outside
  | some (es,s) =>
    if !patched && es.any overshift then .blockedASR
    else if es.any exceptionRequest then .blockedConstraint
    else match s.transfer with
      | none => .returned es ⟨s.regs,s.flags,i.pc,i.r.t⟩
      | some (true,_) => .blockedConstraint
      | some (false,v) =>
        .returned es ⟨s.regs,s.flags,v &&& 0xfffffffe,i.r.t || v.getLsbD 0⟩

theorem permitted (patched : Bool) (i : Input) (r : Option (List (Event Nat) × Frame))
    (es : List (Event Nat)) (post : UserState) (returned : user patched i r = .returned es post) :
    (∀ e ∈ es, exceptionRequest e = false) ∧
    (patched = false → ∀ e ∈ es, overshift e = false) := by
  cases r with
  | none => contradiction
  | some x =>
    obtain ⟨events,s⟩ := x
    rw [user] at returned
    split at returned
    · contradiction
    next first =>
      split at returned
      · contradiction
      next second =>
        have same : events = es := by
          split at returned <;> try contradiction
          all_goals exact (UserOutcome.returned.inj returned).1
        subst es
        simp at second
        exact ⟨second,fun h => by simpa [h] using first⟩

#print axioms fill_index
#print axioms filled
#print axioms clamped
#print axioms original_index
#print axioms permitted
end
end NiuePay.EffectA32
