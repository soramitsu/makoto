import HostMixedReceiptObserved

/-! Combine field observations, record equalities and repeated uses
    of the same projection before contextual arithmetic replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Fields

def fields : Term → List Term
  | .field ty j x => [.field ty j x]
  | .bin _ a b => fields a ++ fields b
  | .test _ x | .not x | .neg x => fields x
  | _ => []

def decompose (p : Schema.Program) (g : Obligation) : Obligation :=
  {g with hyps := g.hyps.flatMap (expand p g.binders)}

def table (g : Obligation) : List Term :=
  ((g.hyps ++ [g.claim]).flatMap fields).eraseDups

def project (p : Schema.Program) (g : Obligation) : Option Obligation :=
  let h := decompose p g
  let n := h.binders.length
  let xs := table h
  if !xs.isEmpty && safe n h && xs.all (observes p h.binders) then
    some (peel (replace n xs h))
  else none

variable [Meaning] {p : Schema.Program} {g h : Obligation}

theorem decomposed (yes : (decompose p g).Valid p) : g.Valid p := by
  intro ρ typed facts
  apply yes ρ typed
  intro t mem
  obtain ⟨u,inList,was⟩ := List.mem_flatMap.mp mem
  exact expanded typed (facts u inList) t was

theorem component {t : Term} {ρ : Valuation} {vs : List Var} (typed : Appropriate p ρ vs)
    (seen : observes p vs t = true) : Fit p false .MathInt (t.val p ρ) ∧ ¬ t.holds p ρ := by
  refine ⟨valid typed seen,?_⟩
  unfold observes at seen
  split at seen <;> first | contradiction | exact id

theorem projected (made : project p g = some h) (yes : h.Valid p) : g.Valid p := by
  unfold project at made
  dsimp only at made
  split at made <;> try contradiction
  rename_i ok
  cases Option.some.inj made
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨_,low⟩,fields⟩ := ok
  exact decomposed (mapped low (fun _ typed a mem => component typed (fields a mem)) (restored yes))

end Receipts.Fields

#print axioms Receipts.Fields.decomposed
#print axioms Receipts.Fields.component
#print axioms Receipts.Fields.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
