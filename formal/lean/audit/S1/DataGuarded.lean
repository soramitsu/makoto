import DataPackage

/-! Two small logical rules. An equality with identical sides proves a
    disjunction containing it. A tested integer below the maximum can be
    incremented. These checks tolerate unrelated aggregate hypotheses. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Guarded
open Schema NativeProof
set_option autoImplicit false
set_option maxHeartbeats 2000000

def reflEq : Term → Bool
  | .bin .eq a b => decide (a = b)
  | _ => false

def increment (g : Obligation) (x : Var) (t : IntTy) (flag : Term) : Bool :=
  let a := Term.var x.name
  decide (x.ty = .Int t ∧ a.range t ∈ g.hyps ∧
    flag.eq (.test false (a.eq (.int (high t)))) ∈ g.hyps ∧ flag.eq .no ∈ g.hyps ∧
    g.claim = (Term.bin .add a (.int 1)).range t)

def validStep (g : Obligation) : Bool :=
  match g.claim with
  | .bin .or a b => reflEq a || reflEq b
  | _ => g.binders.any fun x => match x.ty with
    | .Int t => g.binders.any fun flag => increment g x t (.var flag.name)
    | _ => false

variable [Meaning] {p : Program} {g : Obligation} {ρ : Valuation}

theorem equal {a : Term} (ok : reflEq a = true) : a.holds p ρ := by
  unfold reflEq at ok
  split at ok <;> try contradiction
  rw [Term.holdsEq,of_decide_eq_true ok]

theorem step {x : Var} {t : IntTy} {flag : Term} (member : x ∈ g.binders)
    (ok : increment g x t flag = true) : g.Valid p := by
  intro ρ fit facts
  simp only [increment,decide_eq_true_eq] at ok
  obtain ⟨ty,range,test,no,claim⟩ := ok
  have hx := fit x member
  rw [ty] at hx
  have limits := (between _ _).mp (rangeHolds.mp (facts _ range))
  have check := (facts _ test)
  have drop := (facts _ no)
  rw [Term.holdsEq,Term.valTest,Term.holdsEq,Term.valInt] at check
  rw [Term.holdsEq,noVal,check] at drop
  have ne : ρ x.name ≠ Image.int (high t) := by
    intro same
    have hit : (judged ((Term.var x.name).val p ρ = Image.int (high t))).yes := judgedYes.mpr same
    rw [drop] at hit
    cases hit
  rw [claim,rangeHolds,between]
  simp only [Term.valBin,numeric,Term.valInt,Term.valVar,Image.numInt] at limits ⊢
  generalize value : ρ x.name = d at *
  cases hx with
  | @int _ n _ =>
    simp only [Image.numInt] at limits ⊢
    have gap : n ≠ high t := fun eq => ne (congrArg Image.int eq)
    omega

theorem valid (ok : validStep g = true) : g.Valid p := by
  unfold validStep at ok
  split at ok
  · rename_i shape
    intro ρ _ _
    rw [shape,Term.holdsOr]
    exact (Bool.or_eq_true_iff.mp ok).imp equal equal
  · obtain ⟨x,mem,ok⟩ := List.any_eq_true.mp ok
    split at ok <;> try contradiction
    obtain ⟨_,_,yes⟩ := List.any_eq_true.mp ok
    exact step mem yes

/-- A row names the exact route at each position. A failed certificate
    never falls back to a logical rule. -/
def replay (k : DirectAffineGoal.Kernel) : Replay (Option Cert.Certificate) where
  check opt g := match opt with
    | some c => c.covers k g
    | none => validStep g
  sound := by
    intro _ p opt g ok
    cases opt with
    | some c => exact Cert.certified ok
    | none => exact valid ok

open Cert in
omit [Meaning] in
theorem original {k : DirectAffineGoal.Kernel} {cs : List Certificate} {gs : List Obligation} :
    coversAll k cs gs = row (replay k) (cs.map some) gs := by
  induction cs generalizing gs with
  | nil => cases gs <;> rfl
  | cons c cs ih =>
    cases gs with
    | nil => rfl
    | cons g gs => simp only [coversAll,List.map_cons,row,ih]; rfl

#print axioms step
#print axioms valid
#print axioms replay
end Makoto.S1.Raw.Full.Goal.Package.Guarded
