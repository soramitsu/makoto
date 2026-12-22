import EffectProgram

/-! Arithmetic and exhaustion semantics for the execution projection. -/
namespace NiuePay.EffectRuntime
open EffectProgram
set_option autoImplicit false

inductive Op where
  | add | sub | inv
  deriving DecidableEq

def applyOp {n : Nat} (op : Op) (x y : BitVec n) :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .inv => ~~~x

theorem truncate (op : Op) (x y : BitVec 64) (w : Nat) (small : w ≤ 64) :
    (applyOp op x y).setWidth w = applyOp op (x.setWidth w) (y.setWidth w) := by
  cases op with
  | add => exact BitVec.setWidth_add _ _ small
  | inv => exact BitVec.setWidth_not small
  | sub =>
    simp only [applyOp,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,
               BitVec.setWidth_add _ _ small,BitVec.setWidth_not small]
    simp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    rfl

/-- The stored mask is the actual right operand of the generated AND.
The result is compared to the smaller arithmetic operation, including
unsigned wraparound at the C word width. -/
theorem masked (op : Op) (w mask : Nat) (small : w ≤ 64) (bits : mask = 2^w-1)
    (x y : BitVec 64) :
    (applyOp op x y &&& BitVec.ofNat 64 mask).toNat =
      (applyOp op (x.setWidth w) (y.setWidth w)).toNat := by
  have bound : 2^w ≤ (2^64 : Nat) := Nat.pow_le_pow_right (by decide) small
  have maskBound : mask < 2^64 := by omega
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt maskBound,bits,
      Nat.and_two_pow_sub_one_eq_mod,← truncate _ _ _ _ small,BitVec.toNat_setWidth]

theorem pack (w : Nat) (small : w ≤ 64) (x : BitVec w) :
    (x.setWidth 64).toNat = x.toNat ∧ (x.setWidth 64).setWidth w = x := by
  exact ⟨BitVec.toNat_setWidth_of_le small,by rw [BitVec.setWidth_setWidth (by omega)]; simp⟩

theorem signed (x : Int) (lo : -9223372036854775808 ≤ x) (hi : x < 9223372036854775808) :
    (BitVec.ofInt 64 x).toInt = x := BitVec.toInt_ofInt_eq_self (by decide) lo hi

theorem reverseSigned (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

variable {A B S T : Type}

/-- Interpret the reserved exhaustion action before calling foreign primitives. -/
def guarded (id : Nat) (m : Model A S) : Model A S :=
  {m with send := fun key args s => if key = id then (.abort,s) else m.send key args s}

theorem simulation (id : Nat) {s : Model A S} {c : Model B T} {value : B → A}
    {state : T → S} (law : Models s c value state) :
    Models (guarded id s) (guarded id c) value state := by
  refine ⟨law.atom,law.app,law.truth,law.number,?_,law.index,law.cells,law.close⟩
  intro key args t
  simp only [guarded]
  split
  · rfl
  · exact law.send _ _ _

theorem stop (id : Nat) (m : Model A S) (t : S) (tail : Stmt) :
    run (guarded id m) (.seq (.action id []) tail) t = (.abort,t) := by
  simp [run,guarded,resume]

theorem absorbing (id : Nat) (m : Model A S) (t : S)
    (is : List Int) (body : S → Int → Result S) (next : S → Result S) :
    resume (is.foldl (fun acc i => resume acc (body · i))
      (run (guarded id m) (.action id []) t)) next = (.abort,t) := by
  have h : run (guarded id m) (.action id []) t = (.abort,t) := by simp [run,guarded]
  rw [h]
  induction is with
  | nil => rfl
  | cons j is ih => exact ih

/-- Measured as the number of remaining bytes. The positive case needs
    a contract on the size-choice primitive and normal completion of the
    memory operation. A zero step cannot prove a strict decrease. -/
def next (count : Int) (bytes : Nat) : Int :=
  if count < 0 then count + bytes else count - bytes

theorem progress (count : Int) (bytes : Nat) (pos : 0 < bytes)
    (bounded : bytes ≤ count.natAbs) : (next count bytes).natAbs < count.natAbs := by
  unfold next
  split <;> omega

theorem stalled (count : Int) (fuel : Nat) :
    (List.range fuel).foldl (fun c _ => next c 0) count = count := by
  suffices h : ∀ xs : List Nat, xs.foldl (fun c _ => next c 0) count = count from h _
  intro xs
  induction xs with
  | nil => rfl
  | cons n xs ih => simpa [next] using ih

theorem stalledWord (x : BitVec 64) : x + 0 = x ∧ x - 0 = x := by simp

#print axioms progress
#print axioms stalled
#print axioms stalledWord
#print axioms truncate
#print axioms masked
#print axioms pack
#print axioms signed
#print axioms reverseSigned
#print axioms simulation
#print axioms stop
#print axioms absorbing
end NiuePay.EffectRuntime
