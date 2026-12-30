import HostMixedReceiptIndexedFacts

/-! Every fresh read value follows from a typed base and a concrete
    valuation. Extend the original goal only with proved consequences,
    then check the projected source using the original ordered weights. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def table (g : Obligation) :=
  ((g.claim :: g.hyps).flatMap reads).eraseDups

def extra (xs hs : List Term) : List Term :=
  xs.zipIdx.flatMap fun (x,i) => (xs.take i).flatMap (sameRead x) ++ rangeFact hs x

def enriched (g : Obligation) (xs : List Term) : Obligation :=
  {g with hyps := g.hyps ++ extra xs g.hyps}

def project (p : Schema.Program) (g : Obligation) : Option Obligation :=
  let h := prep p g
  let xs := table h
  let n := next h
  if !xs.isEmpty && decide (xs.length ≤ 48) && xs.all (readable h.binders) &&
      Fields.safe n (enriched h xs) then
    some (Fields.replace n xs (enriched h xs))
  else none

variable [Meaning] {p : Schema.Program} {g h : Obligation} {xs : List Term}

theorem restored (checked : ∀ a ∈ xs, readable g.binders a = true)
    (ok : (enriched g xs).Valid p) : g.Valid p := by
  intro ρ typed hyps
  apply ok ρ typed
  intro t mem
  rcases List.mem_append.mp mem with old | additional
  · exact hyps _ old
  obtain ⟨⟨x,i⟩,inside,here⟩ := List.mem_flatMap.mp additional
  rcases List.mem_append.mp here with same | range
  · obtain ⟨y,_,fromPair⟩ := List.mem_flatMap.mp same
    exact congruent t fromPair
  exact ranges (checked x (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inside))) t range

theorem projected (made : project p g = some h) (yes : h.Valid p) : g.Valid p := by
  unfold project at made
  dsimp only at made
  split at made <;> try contradiction
  rename_i seen
  cases Option.some.inj made
  simp only [Bool.and_eq_true,List.all_eq_true] at seen
  obtain ⟨⟨_,checked⟩,low⟩ := seen
  exact prepared (restored checked (Fields.mapped low
    (fun _ typed a mem => integerRead typed (checked a mem)) yes))

end Receipts.Indexed

#print axioms Receipts.Indexed.restored
#print axioms Receipts.Indexed.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
