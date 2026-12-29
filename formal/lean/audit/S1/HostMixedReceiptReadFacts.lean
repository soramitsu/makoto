import HostMixedReceiptReadings

/-! Under an interpretation of the projected sequence and index
    terms, each generated alias or default fact holds. Negative and
    oversized indices both return the specified default. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Named

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {data : Term → List Image}

structure Read.Realized (p : Schema.Program) (ρ : Valuation) (data : Term → List Image)
    (r : Read) : Prop where
  size : (r.size.val p ρ).num = (data r.size).length
  atIndex : r.result.val p ρ = nth (.int 0) (data r.size) (r.index.val p ρ).num

theorem Read.implied {r : Read} {seen : List Read}
    (current : r.Realized p ρ data) (prior : ∀ t ∈ seen, t.Realized p ρ data) :
    ∀ h ∈ r.premises seen, h.holds p ρ := by
  intro h mem
  rcases List.mem_append.mp mem with earlier | bound
  · obtain ⟨t,inside,rfl⟩ := List.mem_map.mp earlier
    have read := prior _ (List.mem_filter.mp inside).1
    have size := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp inside).2).1
    simp only [Term.holdsImp,Term.holdsEq,current.atIndex,read.atIndex,size]
    intro eq
    rw [eq]
  obtain rfl := List.mem_singleton.mp bound
  rw [Term.holdsOr]
  by_cases valid : 0 ≤ (r.index.val p ρ).num ∧ (r.index.val p ρ).num < (data r.size).length
  · left
    split
    · simpa only [Term.holdsLt,current.size] using valid.2
    simpa only [Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,Image.numInt,current.size] using valid
  right
  simp only [Term.holdsEq,Term.valInt,current.atIndex,nth]
  split
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  rfl

theorem observations {xs : List Read} (facts : ∀ r ∈ xs, r.Realized p ρ data) :
    ∀ h ∈ readings xs, h.holds p ρ := by
  intro h mem
  obtain ⟨⟨r,i⟩,inside,generated⟩ := List.mem_flatMap.mp mem
  have seen := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inside)
  exact Read.implied (facts _ seen) (fun t m => facts t (List.mem_of_mem_take m)) _ generated

end Receipts.Named
#print axioms Receipts.Named.observations
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
