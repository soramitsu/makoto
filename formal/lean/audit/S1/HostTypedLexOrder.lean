import DataRankedGuard

/-! A finite list of independent, unbounded components. A strict
    drop permits arbitrary resets of all later positions. Calls to
    earlier declarations can reset the entire tuple. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}

def selector : Spec → Option Nat
  | ⟨.Local k,.MathInt,_⟩ | ⟨.SeqLen ⟨.Local k,_,_⟩,.MathInt,_⟩ => some k
  | _ => none

def positions (g : SpecFn) := (g.decreases.mapM selector).getD []

def Smaller : List Nat → View → View → Prop
  | [],_,_ => False
  | k::ks,w,v => size (w.cur k) < size (v.cur k) ∨
    (size (w.cur k) = size (v.cur k) ∧ Smaller ks w v)

theorem ranked (ks : List Nat) : WellFounded (Smaller ks) := by
  induction ks with
  | nil =>
    exact ⟨fun v => Acc.intro v fun _ h => False.elim h⟩
  | cons k ks ih =>
    let rel : WellFoundedRelation View := ⟨Smaller ks,ih⟩
    let pair := fun v : View => (size (v.cur k),v)
    apply Subrelation.wf _ (InvImage.wf pair (Prod.lex Nat.lt_wfRel rel).wf)
    intro w v drop
    exact Prod.lex_def.mpr drop

abbrev Call := Nat × List Image

def Inside (p : Schema.Program) (i : Nat) (ys xs : List Image) :=
  ∃ g, p.specFns[i]? = some g ∧ Smaller (positions g) (.given g ys) (.given g xs)

def Less (p : Schema.Program) (a b : Call) :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ Inside p b.1 a.2 b.2)

theorem localOrder (p : Schema.Program) (i : Nat) : WellFounded (Inside p i) := by
  cases idx : p.specFns[i]? with
  | none =>
    refine ⟨fun xs => Acc.intro xs fun ys h => ?_⟩
    obtain ⟨g,atFn,_⟩ := h
    rw [idx] at atFn
    contradiction
  | some g =>
    apply Subrelation.wf _ (InvImage.wf (View.given g) (ranked (positions g)))
    intro ys xs h
    obtain ⟨decl,atFn,drop⟩ := h
    cases Option.some.inj (atFn.symm.trans idx)
    exact drop

theorem order (p : Schema.Program) : WellFounded (Less p) := by
  constructor
  rintro ⟨i,xs⟩
  induction i using Nat.strongRecOn generalizing xs with
  | ind i earlier =>
    have acc := (localOrder p i).apply xs
    induction acc with
    | intro xs _ later =>
      apply Acc.intro
      rintro ⟨j,ys⟩ (lt|⟨same,drop⟩)
      · exact earlier j lt ys
      change j = i at same
      subst j
      exact later ys drop

#print axioms ranked
#print axioms localOrder
#print axioms order
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank
