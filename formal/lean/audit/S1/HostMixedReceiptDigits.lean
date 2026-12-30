import HostMixedReceiptDigitReads
import HostMixedReceiptBatches

/-! Select one actual byte slice with three distinct read expressions.
    Prove that checking the resulting arithmetic with fresh integer
    binders suffices for the original typed question. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Digits
open NativeProof EvidenceReplay Reads

def subscript (v : Var) : Term → Option Term
  | .bin .eq (.var _) (.get (.Int .U8) a i) => if a = .var v.name then some i else none
  | _ => none

def candidate (g : Obligation) (v : Var) : Option Triple := do
  guard (v.ty = .Slice (.Int .U8))
  let [x,.int i,.int j] := (g.hyps.filterMap (subscript v)).eraseDups | none
  guard (0 ≤ i ∧ 0 ≤ j)
  return ⟨v,x,i.toNat,j.toNat⟩

def project (g : Obligation) (s : Triple) : Obligation :=
  let n := Reads.fresh g
  { g with
    binders := g.binders ++ (List.range 3).map (fun i => ⟨n+i,.MathInt,.result⟩)
    hyps := g.hyps.map (s.change n) ++ s.guards n
    claim := s.change n g.claim }

def lower (g : Obligation) : Option Obligation := do
  let s ← g.binders.findSome? (candidate g)
  guard (g.binders.any fun v => decide (v.name = s.source.name ∧ v.ty = .Slice (.Int .U8)))
  let n := Reads.fresh g
  guard (decide (s.source.id < n) && s.index.low n && g.claim.low n && g.hyps.all (Term.low n))
  return project g s

variable [Meaning] {p : Schema.Program} {g h : Obligation}

theorem sufficient (made : lower g = some h) (yes : h.Valid p) : g.Valid p := by
  simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    List.any_eq_true,decide_eq_true_eq,Bool.and_eq_true,Option.pure_def,Option.some.injEq] at made
  obtain ⟨s,_,_,⟨v,inside,name,ty⟩,_,⟨⟨⟨lt,small⟩,claim⟩,hyp⟩,rfl⟩ := made
  intro ρ bound facts
  let n := Reads.fresh g
  have typed := bound v inside
  rw [name,ty] at typed
  have agree : Agree n ρ (s.assign n p ρ) := Triple.preserved
  have equalities := Triple.names (p := p) (ρ := ρ) lt small
  refine (Term.sameHolds claim agree).mpr ((Triple.rewritten equalities g.claim).mp
    (yes (s.assign n p ρ) ?_ ?_))
  · intro u mem
    simp only [project,List.mem_append] at mem
    rcases mem with old | new
    · have before : u.id < n := (Expansion.freshIndex g.binders 0).2 _ old
      rw [show s.assign n p ρ u.name = ρ u.name from (agree.1 _ _ before).symm]
      exact bound _ old
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
    exact Triple.newTyped typed (Nat.le_add_right n i)
  intro t mem
  simp only [project,List.mem_append] at mem
  rcases mem with old | guard
  · obtain ⟨q,seen,rfl⟩ := List.mem_map.mp old
    exact (Triple.rewritten equalities q).mpr
      ((Term.sameHolds (List.all_eq_true.mp hyp _ seen) agree).mp (facts _ seen))
  exact Triple.entailed equalities t guard

def additional (g : Obligation) :=
  lower (Focus.complete (Contextual.norm (Focus.complete g)))

theorem original (made : additional g = some h) (yes : h.Valid p) : g.Valid p :=
  Focus.original (Contextual.normalized (Focus.original (sufficient made yes)))

def joined : Modeled where
  check _ raw g := Focus.recorded .focused raw fun ws =>
    (additional (dutyOf g)).any (Focus.project ws)
  sound := by
    intro p raw g hit m _
    letI : Meaning := m
    obtain ⟨_,_,_,_,ok⟩ := Focus.authentic hit
    obtain ⟨h,made,verified⟩ := (Option.any_eq_true ..).mp ok
    exact asDuty.mp (original made (Focus.projected verified))

end Receipts.Digits

#print axioms Receipts.Digits.sufficient
#print axioms Receipts.Digits.original
#print axioms Receipts.Digits.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
