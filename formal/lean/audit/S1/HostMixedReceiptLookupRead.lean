import HostMixedReceiptLookupVars

/-! The integer read is one of the literal's indexed cases, or zero
    outside its domain. The final disjunct handles negative indices
    and empty lists as well. See native_proof/reads.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lookup

open Search

def choice (n : Nat) (v : Int) : Term :=
  .bin .and (eq idxV (.int n)) (eq el (.int v))
def rangeV (xs : List Int) : Term := .bin .and (pos idxV) (lt idxV (.int xs.length))
def readings (xs : List Int) : Term :=
  let base := Term.bin .and (.not (rangeV xs)) (eq el (.int 0))
  xs.zipIdx.foldr (fun (v,j) t => .bin .or (choice j v) t) base


variable [Meaning] {p : Schema.Program} {ρ : Valuation} {xs : List Int}
    {yes : Bool} {i : Int}

theorem casesTrue {base : Term} {entries : List (Int × Nat)}
    (known : base.holds p ρ ∨ ∃ e ∈ entries, (choice e.2 e.1).holds p ρ) :
    (entries.foldr (fun (v,j) t => Term.bin .or (choice j v) t) base).holds p ρ := by
  induction entries with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,or_false] at known
    exact known
  | cons e more ih =>
    rw [List.foldr_cons,Term.holdsOr]
    rcases known with outside | ⟨q,mem,inside⟩
    · exact .inr (ih (.inl outside))
    rcases List.mem_cons.mp mem with rfl | later
    · exact .inl inside
    exact .inr (ih (.inr ⟨q,later,inside⟩))

theorem readCase : (readings xs).holds p (realize xs yes i) := by
  apply casesTrue
  by_cases inside : 0 ≤ i ∧ i < xs.length
  · have lo : i.toNat < xs.length := by omega
    right
    refine ⟨(xs[i.toNat],i.toNat),List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem lo),?_⟩
    change Image.int i = Image.int i.toNat ∧ Search.elem (values xs) i = Image.int xs[i.toNat]
    exact ⟨congrArg Image.int (by omega),item inside.1 inside.2⟩
  left
  change (¬(0 ≤ i ∧ i < xs.length)) ∧ Search.elem (values xs) i = Image.int 0
  refine ⟨inside,?_⟩
  unfold Search.elem nth
  split
  · rw [List.getElem?_eq_none (by simp only [values,Image.childrenNode,List.length_map]; omega)]
    rfl
  rfl

end Receipts.Lookup

#print axioms Receipts.Lookup.casesTrue
#print axioms Receipts.Lookup.readCase
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
