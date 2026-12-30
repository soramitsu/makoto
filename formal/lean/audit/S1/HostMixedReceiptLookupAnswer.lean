import HostMixedReceiptAbsence

/-! Recover the tag and payload of a finite literal search from the
    actual returned option, range guard and two copies. If the key
    occurs in the literal, an absent answer contradicts the decoded
    contract at that index. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lookup

open Search

def answer (yes : Bool) (i : Int) : Image :=
  if yes then .node .some [.int i] else .node .none []

structure Result (xs : List Int) (key : Int) (yes : Bool) (i : Int) : Prop where
  range : yes = true → (0 ≤ i ∧ i ≤ 18446744073709551615)
  found : yes = true → (i < xs.length ∧ Search.elem (values xs) i = .int key)
  required : key ∈ xs → yes = true

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {xs : List Int} {k : Int}

theorem responses (typed : Fit p false opt (ρ (.free 1 opt)))
    (hyps : ArrayRecipe.Given p ρ (Search.request xs k)) :
    ∃ yes i, (o 3).val p ρ = answer yes i ∧ Result xs k yes i := by
  simp only [Search.request,ArrayRecipe.givenCons,ArrayRecipe.givenNil,and_true,Search.eq,
    Term.holdsEq,Term.valVar,v,o,literalVal] at hyps
  obtain ⟨input,limits,post,two,three⟩ := hyps
  change (Search.result (v 0 (array xs.length)) (.int k) (o 1)).holds p ρ at post
  have stable : Stable p ρ (v 0 (array xs.length)) (values xs) := input ▸ variableStable _ _
  simp only [o,v,Term.valVar,three,two]
  generalize atOne : ρ (.free 1 opt) = d at typed ⊢
  change (o 1).val p ρ = d at atOne
  cases typed with
  | none =>
    rw [Search.absent (p := p) (ρ := ρ) (r := o 1) stable (intStable k) atOne] at post
    refine ⟨false,0,rfl,fun h => by contradiction,fun h => by contradiction,?_⟩
    intro mem
    obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨lo,eq⟩ := List.getElem?_eq_some_iff.mp hit
    apply False.elim
    apply post j (by omega) (by simp [values,lo])
    rw [item (by omega) (by omega)]
    simp [eq]
  | @some _ d fit =>
    cases fit with
    | @int _ i _ =>
      rw [Search.present (p := p) (ρ := ρ) (r := o 1) stable (intStable k) atOne] at post
      rw [Search.bounded,Term.holdsAll] at limits
      have carried := limits (.int i) (.int (by simp))
      rw [Term.holdsImp] at carried
      have range := carried (by
        simp [o,Search.eq,someResult,b,v,Valuation.with,Image.children] at atOne ⊢
        exact atOne)
      refine ⟨true,i,rfl,?_,?_,fun _ => rfl⟩
      · intro _
        simpa [within,pos,le,b,Valuation.with,Image.num] using range
      · intro _
        simpa [values] using post

end Receipts.Lookup

#print axioms Receipts.Lookup.responses
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
