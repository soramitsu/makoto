import DataArithmeticGroundMethod

/-! Recognize guarded pointwise facts for a sequence. The quantified name
    must be absent from all expressions hoisted outside its scope. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Regions
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
inductive Region where
  | filled
  | retained
  deriving DecidableEq

structure Window where
  id : Nat
  ty : Schema.Ty
  seq : Term
  lo : Term
  hi : Term
  side : Region
  src : Term

def Window.text (w : Window) : Term :=
  let i := Term.var (.bound w.id)
  let atIndex := Term.get w.ty w.seq i
  .all w.id .MathInt <| match w.side with
    | .filled =>
      ((w.lo.le i).and (i.lt w.hi)).imp (atIndex.eq w.src)
    | .retained =>
      (((Term.int 0).le i).and (i.lt (.len w.seq))).imp
        ((Term.bin .or (i.lt w.lo) (w.hi.le i)).imp (atIndex.eq (.get w.ty w.src i)))

def suggestion : Term → Option Window
  | .all i .MathInt (.bin .imp (.bin .and (.bin .le lo _) (.bin .lt _ hi))
      (.bin .eq (.get ty a _) v)) => some ⟨i,ty,a,lo,hi,.filled,v⟩
  | .all i .MathInt (.bin .imp _ (.bin .imp (.bin .or (.bin .lt _ lo) (.bin .le hi _))
      (.bin .eq (.get ty a _) (.get _ src _)))) => some ⟨i,ty,a,lo,hi,.retained,src⟩
  | _ => none

def read (a : Term) : Option Window := do
  let w ← suggestion a
  guard (a = w.text ∧ w.seq.skips w.id ∧ w.lo.skips w.id ∧ w.hi.skips w.id ∧ w.src.skips w.id)
  return w

variable [Meaning]

def covers (p : Schema.Program) (ρ : Valuation) (w : Window) (z : Int) :=
  let lo := (w.lo.val p ρ).num
  let hi := (w.hi.val p ρ).num
  match w.side with
  | .filled => lo ≤ z ∧ z < hi
  | .retained => (0 ≤ z ∧ z < (w.seq.val p ρ).children.length) ∧ (z < lo ∨ hi ≤ z)

noncomputable def result (p : Schema.Program) (ρ : Valuation) (w : Window) (z : Int) :=
  match w.side with
  | .filled => w.src.val p ρ
  | .retained => nth (Goal.default p w.ty) (w.src.val p ρ).children z

def MeaningAt (p : Schema.Program) (ρ : Valuation) (w : Window) :=
  ∀ z, covers p ρ w z → nth (Goal.default p w.ty) (w.seq.val p ρ).children z = result p ρ w z

variable {p : Schema.Program} {ρ : Valuation} {w : Window} {a : Term}

theorem opened (ok : read a = some w) :
    a.holds p ρ ↔ MeaningAt p ρ w := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨w',_,_,⟨same,arr,lo,hi,src⟩,eq⟩ := ok
  subst w
  have stable (u : Term) (h : u.skips w'.id = true) (z : Int) :
      u.val p (ρ.with (.bound w'.id) (.int z)) = u.val p ρ := Term.apartVal h (by simp)
  rw [same,Window.text,Term.holdsAll]
  constructor
  · intro all z range
    have found := all (.int z) .math
    cases r : w'.side <;>
      simp [r,stable _ arr,stable _ lo,stable _ hi,stable _ src,Valuation.with,covers,result] at found range ⊢
    · exact found range.1 range.2
    exact found range.1.1 range.1.2 range.2
  · intro all d fit
    cases fit with
    | @math z =>
      have found := all z
      cases r : w'.side <;>
        simp [r,stable _ arr,stable _ lo,stable _ hi,stable _ src,Valuation.with,covers,result] at found ⊢
      · exact found
      exact found
end

/-! Use an existing checked method for scalar premises. Move bounds at
    a loop exit in the direction needed by the guarded region. -/
section
open Carriers.Live

def ask (s : Method) (p : Schema.Program) (g : Obligation) (a : Term) :=
  s.solve p (.obligation {g with claim := a})

def empty (s : Method) (p : Schema.Program) (g : Obligation) (w : Window) :=
  decide (w.side = .filled) && ask s p g (w.hi.le w.lo)

def aligned (u w : Window) : Bool :=
  decide (w.side = u.side ∧ w.lo = u.lo ∧ w.ty = u.ty ∧ w.src = u.src)

def exit (s : Method) (p : Schema.Program) (g : Obligation) (u w : Window) : Bool :=
  decide (w.seq = u.seq) && match w.side with
    | .filled => ask s p g (w.hi.le u.hi)
    | .retained => ask s p g (u.hi.le w.hi)

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation}
    {a : Term} {u w : Window} {s : Method}

theorem asked (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : ask s p g a = true) : a.holds p ρ := by
  have proof : Obligation.Valid p {g with claim := a} :=
    s.sound (c := .obligation {g with claim := a}) facts ok
  exact proof ρ typed hs

theorem vacuous (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (ok : empty s p g w = true) :
    MeaningAt p ρ w := by
  intro z h
  obtain ⟨side,ord⟩ := Bool.and_eq_true_iff.mp ok
  have le := Term.holdsLe.mp (asked facts typed hs ord)
  simp only [covers,of_decide_eq_true side] at h
  omega

theorem survives (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (prev : MeaningAt p ρ u)
    (same : aligned u w = true) (ok : exit s p g u w = true) :
    MeaningAt p ρ w := by
  intro z h
  obtain ⟨side,lo,ty,src⟩ := of_decide_eq_true same
  obtain ⟨arr,ord⟩ := Bool.and_eq_true_iff.mp ok
  have seq := of_decide_eq_true arr
  have r : result p ρ w z = result p ρ u z := by simp only [result,side,src,ty]
  rw [seq,ty,r]
  apply prev z
  cases kind : u.side
  · simp only [side,kind] at ord
    have high := Term.holdsLe.mp (asked facts typed hs ord)
    simp only [covers,side,kind,lo] at h ⊢
    omega
  simp only [side,kind] at ord
  have high := Term.holdsLe.mp (asked facts typed hs ord)
  simp only [covers,side,kind,lo,seq] at h ⊢
  omega
end

#print axioms opened
#print axioms asked
#print axioms vacuous
#print axioms survives
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Regions
