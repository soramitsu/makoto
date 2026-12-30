import DataArithmeticRegionFacts

/-! Transport a guarded read through one point update. A filled region
    gains the indexed element at its right endpoint. A retained region
    excludes that position from the reads it has to preserve. -/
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
open Carriers.Live

def step (s : Method) (p : Schema.Program) (g : Obligation) (u w : Window) (i v : Term) :=
  ask s p g (i.eq u.hi) && ask s p g (w.hi.eq (.bin .add i (.int 1))) &&
    match w.side with
    | .filled => decide (v = w.src) && ask s p g ((Term.int 0).le i) &&
      ask s p g (i.lt (.len u.seq))
    | .retained => ask s p g (w.lo.le i)

def written (s : Method) (p : Schema.Program) (g : Obligation) (u w : Window) :=
  match Receipts.Limits.lookupValue w.seq g.hyps with
  | .set _ a i v => decide (a = u.seq) && step s p g u w i v
  | _ => false

theorem sameIndex (xs : List Image) (d v : Image) (i : Int)
    (lo : 0 ≤ i) (hi : i < xs.length) :
    nth d (Goal.replace xs i v) i = v := by
  have bound : i.toNat < xs.length := by omega
  simp [nth,Goal.replace,lo,bound]

theorem sameSize (xs : List Image) (v : Image) (i : Int) :
    (Goal.replace xs i v).length = xs.length := by
  unfold Goal.replace
  split <;> simp

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation}
    {i v : Term} {u w : Window} {s : Method}

theorem advanced (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (prev : MeaningAt p ρ u)
    (same : aligned u w = true)
    (update : (w.seq.val p ρ).children =
      Goal.replace (u.seq.val p ρ).children (i.val p ρ).num (v.val p ρ))
    (ok : step s p g u w i v = true) :
    MeaningAt p ρ w := by
  intro z h
  obtain ⟨side,lo,ty,src⟩ := of_decide_eq_true same
  obtain ⟨pairs,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨old,new⟩ := Bool.and_eq_true_iff.mp pairs
  have left := congrArg Image.num (Term.holdsEq.mp (asked facts typed hs old))
  have next := congrArg Image.num (Term.holdsEq.mp (asked facts typed hs new))
  simp only [Term.valBin,numeric,Term.valInt,Image.numInt] at next
  have notAt (apart : (i.val p ρ).num ≠ z) (inside : covers p ρ u z) :
      nth (Goal.default p w.ty) (w.seq.val p ρ).children z = result p ρ w z := by
    have r : result p ρ w z = result p ρ u z := by simp only [result,side,src,ty]
    rw [ty,update,ReadAlias.otherIndex _ _ _ _ _ apart,r]
    exact prev z inside
  cases kind : w.side
  · have uSide := side.symm.trans kind
    simp only [kind,Bool.and_eq_true,decide_eq_true_eq] at rest
    obtain ⟨⟨value,min⟩,max⟩ := rest
    by_cases atIndex : (i.val p ρ).num = z
    · subst z
      have low := Term.holdsLe.mp (asked facts typed hs min)
      have high : (i.val p ρ).num < (u.seq.val p ρ).children.length := Term.holdsLt.mp (asked facts typed hs max)
      rw [update,sameIndex (u.seq.val p ρ).children _ _ _ low high]
      simp only [value,result,kind]
    apply notAt atIndex
    simp only [covers,kind,uSide,lo] at h ⊢
    omega
  have uSide := side.symm.trans kind
  simp only [kind] at rest
  have low := Term.holdsLe.mp (asked facts typed hs rest)
  simp only [covers,kind,lo,update,sameSize] at h
  rw [lo] at low
  apply notAt (by omega)
  simp only [covers,uSide]
  omega

theorem changed (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (prev : MeaningAt p ρ u)
    (same : aligned u w = true) (ok : written s p g u w = true) :
    MeaningAt p ρ w := by
  unfold written at ok
  split at ok <;> try contradiction
  rename_i q a i v found
  obtain ⟨eq,guard⟩ := Bool.and_eq_true_iff.mp ok
  have known := (Receipts.Limits.found hs w.seq).symm
  rw [found,of_decide_eq_true eq,Term.valSet] at known
  exact advanced facts typed hs prev same (congrArg Image.children known) guard
end

/-! Specialize an established region at a concrete or symbolic index.
    Retained positions need both sequence bounds and the disjunction that
    puts the index outside the written interval. -/
section
open Carriers.Live

def point (s : Method) (p : Schema.Program) (g : Obligation) (w : Window)
    (ty : Schema.Ty) (a i v : Term) :=
  decide (ty = w.ty) && ask s p g (a.eq w.seq) &&
    match w.side with
    | .filled => ask s p g (w.lo.le i) && ask s p g (i.lt w.hi) && ask s p g (w.src.eq v)
    | .retained =>
      ask s p g ((Term.int 0).le i) && ask s p g (i.lt (.len w.seq)) &&
      (ask s p g (i.lt w.lo) || ask s p g (w.hi.le i)) &&
      ask s p g ((Term.get ty w.src i).eq v)

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation}
    {a i v : Term} {w : Window} {s : Method} {ty : Schema.Ty}

theorem atPoint (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps) (prev : MeaningAt p ρ w)
    (ok : point s p g w ty a i v = true) : ((Term.get ty a i).eq v).holds p ρ := by
  obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨kind,arr⟩ := Bool.and_eq_true_iff.mp both
  have seq := Term.holdsEq.mp (asked facts typed hs arr)
  have same : ty = w.ty := of_decide_eq_true kind
  rw [Term.holdsEq,Term.valGet,seq,same]
  apply Eq.trans (b := result p ρ w (i.val p ρ).num)
  · apply prev
    cases side : w.side
    · simp only [side,Bool.and_eq_true] at rest
      simp only [covers,side]
      exact ⟨Term.holdsLe.mp (asked facts typed hs rest.1.1),
        Term.holdsLt.mp (asked facts typed hs rest.1.2)⟩
    simp only [side,Bool.and_eq_true,Bool.or_eq_true] at rest
    obtain ⟨⟨⟨low,high⟩,outside⟩,_⟩ := rest
    simp only [covers,side]
    refine ⟨⟨Term.holdsLe.mp (asked facts typed hs low),Term.holdsLt.mp (asked facts typed hs high)⟩,?_⟩
    rcases outside with before | after
    · exact .inl (Term.holdsLt.mp (asked facts typed hs before))
    exact .inr (Term.holdsLe.mp (asked facts typed hs after))
  cases side : w.side
  · simp only [side,Bool.and_eq_true] at rest
    rw [result,side]
    exact Term.holdsEq.mp (asked facts typed hs rest.2)
  simp only [side,Bool.and_eq_true] at rest
  have answer := Term.holdsEq.mp (asked facts typed hs rest.2)
  rw [Term.valGet,same] at answer
  rw [result,side]
  exact answer
end

#print axioms sameIndex
#print axioms sameSize
#print axioms advanced
#print axioms changed
#print axioms atPoint
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Regions
