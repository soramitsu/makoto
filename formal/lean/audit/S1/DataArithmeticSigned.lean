import DataArithmeticPremises

/-! Canonical arithmetic for truncating division and remainder. The
    identities use integer projections of the two terms and do not assume
    any specification index or machine width. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
def quotient (x y : Term) :=
  Term.ite (.bin .ge x (.int 0)) (.bin .div x y) (.neg (.bin .div (.neg x) y))

def remainder (x y : Term) :=
  Term.bin .sub x (.bin .mul (quotient x y) y)

def absolute (x : Term) :=
  Term.ite (x.lt (.int 0)) (.neg x) x

def reconstruction (x y : Term) :=
  x.eq (.bin .add (.bin .mul (quotient x y) y) (remainder x y))

def size (x y : Term) := (absolute (remainder x y)).lt (absolute y)

def sign (x y : Term) :=
  let r := remainder x y
  Term.bin .or (r.eq (.int 0)) (.bin .iff (r.lt (.int 0)) (x.lt (.int 0)))

variable {p : Schema.Program} [Meaning] {ρ : Valuation}

theorem qValue (x y : Term) :
    (quotient x y).val p ρ = .int ((x.val p ρ).num.tdiv (y.val p ρ).num) := by
  simp only [quotient,Term.valIte,Term.holdsGe,Term.valInt,Term.valNeg,Term.valBin,numeric,Image.numInt]
  split
  · rename_i nonneg
    rw [Int.tdiv_eq_ediv_of_nonneg nonneg]
  rename_i neg
  rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -(x.val p ρ).num by omega),Int.neg_tdiv,Int.neg_neg]

theorem rValue (x y : Term) :
    (remainder x y).val p ρ = .int ((x.val p ρ).num.tmod (y.val p ρ).num) := by
  simp only [remainder,Term.valBin,qValue,numeric,Image.numInt]
  have relation := Int.tdiv_mul_add_tmod (x.val p ρ).num (y.val p ρ).num
  exact congrArg Image.int (by omega)

theorem absValue (x : Term) :
    ((absolute x).val p ρ).num = (x.val p ρ).num.natAbs := by
  simp only [absolute,Term.valIte,Term.holdsLt,Term.valInt,Term.valNeg,Image.numInt]
  split
  · rw [Image.numInt]
    omega
  omega

theorem together (x y : Term) {i : Int} (left : x.val p ρ = .int i) :
    (reconstruction x y).holds p ρ := by
  simp only [reconstruction,Term.holdsEq,Term.valBin,qValue,rValue,left,Image.numInt,numeric]
  rw [Int.tdiv_mul_add_tmod]

theorem smaller (x y : Term) (nonzero : (y.val p ρ).num ≠ 0) :
    (size x y).holds p ρ := by
  simp only [size,Term.holdsLt,absValue,rValue,Image.numInt,Int.natAbs_tmod]
  exact Int.ofNat_lt.mpr (Nat.mod_lt _ (Int.natAbs_pos.mpr nonzero))

theorem sameSign (x y : Term) : (sign x y).holds p ρ := by
  simp only [sign,Term.holdsOr,Term.holdsEq,Term.holdsIff,Term.holdsLt,
    Term.valInt,rValue,Image.numInt]
  by_cases zero : (x.val p ρ).num.tmod (y.val p ρ).num = 0
  · exact .inl (congrArg Image.int zero)
  right
  by_cases positive : 0 ≤ (x.val p ρ).num
  · have := Int.tmod_nonneg (y.val p ρ).num positive
    omega
  have bound := Int.tmod_nonneg (y.val p ρ).num (show 0 ≤ -(x.val p ρ).num by omega)
  rw [Int.neg_tmod] at bound
  omega
end

/-! Recognize complete signed identities after verified expansion of
    nested arithmetic and absolute-value operations. Check scalar carriers
    and the exact nonzero premise where needed. -/
section
def canonical (p : Schema.Program) (a : Term) : Term :=
  match Expansion.normalize p a with
  | .ite c x y => .ite (Expansion.statement p c) (Expansion.normalize p x) (Expansion.normalize p y)
  | b => Expansion.normalize p b

def proposition (p : Schema.Program) : Term → Term
  | .bin .eq a b => (canonical p a).eq (canonical p b)
  | .bin .lt a b => (canonical p a).lt (canonical p b)
  | .bin .or a b => .bin .or (proposition p a) (proposition p b)
  | .bin .iff a b => .bin .iff (proposition p a) (proposition p b)
  | a => a

def scalar (vs : List Var) (a : Term) :=
  vs.any fun v => decide (a = Term.var v.name) && match v.ty with
    | .Int _ | .MathInt => true
    | _ => false

def matchesIdentity (g : Obligation) (a : Term) : Bool :=
  match a with
  | .bin .eq x (.bin .add (.bin .mul _ y) _) =>
    decide (a = reconstruction x y) && scalar g.binders x
  | .bin .lt (.ite _ _ (.bin .sub x (.bin .mul _ y))) _ =>
    decide (a = size x y ∧ y.ne (.int 0) ∈ g.hyps) && scalar g.binders y
  | .bin .or (.bin .eq (.bin .sub x (.bin .mul _ y)) _) _ => decide (a = sign x y)
  | _ => false

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation} {a : Term}

theorem canonicalValue (facts : Follows p m) (t : Term) :
    (canonical p t).val p ρ = t.val p ρ := by
  unfold canonical
  conv => rhs; rw [← Expansion.normalized facts t]
  split
  · rename_i cond x y shape
    rw [shape,Term.valIte,Term.valIte]
    by_cases yes : cond.holds p ρ
    · rw [if_pos ((Expansion.equivalent facts cond).mpr yes),if_pos yes]
      exact Expansion.normalized facts _
    rw [if_neg (mt (Expansion.equivalent facts cond).mp yes),if_neg yes]
    exact Expansion.normalized facts _
  exact Expansion.normalized facts _

theorem propositionSame (facts : Follows p m) (t : Term) :
    (proposition p t).holds p ρ ↔ t.holds p ρ := by
  fun_induction proposition p t <;> simp [canonicalValue facts, *]

theorem integer {vs : List Var} (typed : Receipts.Fields.Appropriate p ρ vs)
    (ok : scalar vs a = true) : ∃ z, a.val p ρ = .int z := by
  obtain ⟨v,mem,pass⟩ := List.any_eq_true.mp ok
  obtain ⟨eq,ty⟩ := Bool.and_eq_true_iff.mp pass
  have fit := typed v mem
  rw [of_decide_eq_true eq,Term.valVar]
  generalize eqv : ρ v.name = d at fit ⊢
  split at ty <;> try contradiction
  all_goals rename_i kind; rw [kind] at fit; cases fit; exact ⟨_,rfl⟩

theorem identity (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (ok : matchesIdentity g a = true) :
    a.holds p ρ := by
  unfold matchesIdentity at ok
  split at ok <;> try contradiction
  · obtain ⟨shape,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,eq⟩ := integer typed good
    rw [of_decide_eq_true shape]
    exact together _ _ eq
  · obtain ⟨shape,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,eq⟩ := integer typed good
    obtain ⟨same,needed⟩ := of_decide_eq_true shape
    have neq := Term.holdsNe.mp (hs _ needed)
    rw [same]
    apply smaller
    rw [eq,Image.numInt]
    rw [eq,Term.valInt] at neq
    exact fun bad => neq (congrArg Image.int bad)
  rw [of_decide_eq_true ok]
  exact sameSign _ _
end

#print axioms qValue
#print axioms rValue
#print axioms absValue
#print axioms together
#print axioms smaller
#print axioms sameSign
#print axioms canonicalValue
#print axioms propositionSame
#print axioms integer
#print axioms identity
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
