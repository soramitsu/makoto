import WeightedCuts
import WeightedGuard

/-! The arm row sees one valuation of the whole guard and therefore
selects exactly the call that is safe in the reflected arrays. -/
namespace Makoto.S1.Weighted
open Projection

variable {q : Shape} {s : Scope} {ds : List Layer}

theorem Prepared.arm (bound : q.Bounded) (pre : Prepared q s []) (b : Bool)
    {ρ : Env} (h : Holds ρ (s.arm q b)) :
    Forest.Lengths ρ q.sizes s.root ∧ ∃ k u, Grid.Point ρ s.last s.sum k u ∧
      (if b then q.yes else q.no).Fits q.sizes k u := by
  obtain ⟨read,flag⟩ := holds_append.mp h
  obtain ⟨prior,facts⟩ := holds_append.mp read
  obtain ⟨_,ok,k,u,pt,fit⟩ := pre ρ prior
  rw [Shape.Accept] at fit
  obtain ⟨safe,selected⟩ := fit _ ok.len ok.bytes
  have link := live_reflects ρ q.sizes s.root
  have eval := Guard.facts_eval bound.2.2.2.2.2.1 ok link pt safe facts
  have tag : ρ.flags (q.guard.out s.base) = b := (holds_cons.mp flag).1
  refine ⟨link.lengths ok,k,u,pt,?_⟩
  rw [Shape.pick,Shape.takeYes,← eval,tag] at selected
  exact selected

theorem Prepared.leaf (bound : q.Bounded) (pre : Prepared q s []) : Valid (s.leaf q) := by
  have ⟨tiny,_,_,_,_,ord,yes,no,_⟩ := bound
  refine ArrayCall.valid_append.mpr ⟨Guard.valid_rows tiny ord ?_,ArrayCall.valid_append.mpr
    ⟨Grid.Call.rows_valid tiny yes (fun _ => pre.arm bound true),
     Grid.Call.rows_valid tiny no (fun _ => pre.arm bound false)⟩⟩
  intro ρ h
  obtain ⟨_,ok,k,u,pt,fit⟩ := pre ρ h
  rw [Shape.Accept] at fit
  exact ⟨k,u,_,ok,live_reflects _ _ _,pt,(fit _ ok.len ok.bytes).1⟩

theorem Prepared.steps (bound : q.Bounded) (pre : Prepared q s ds) :
    Valid (Scope.steps q s ds) := by
  induction ds generalizing s with
  | nil => exact Prepared.leaf bound pre
  | cons d ds ih => exact ArrayCall.valid_append.mpr ⟨pre.control,ih pre.push⟩

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.core :=
  ArrayCall.valid_append.mpr ⟨Chain.helper_valid,Prepared.steps bound (first_prepared safe)⟩

end Makoto.S1.Weighted
