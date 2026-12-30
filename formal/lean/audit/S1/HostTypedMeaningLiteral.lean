import HostTypedMeaningAgreement

/-! Recover the exact literal elements and index of a direct call.
    An empty list, an out-of-range word or an inadmissible index leaves
    the call unproved. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev total (a b : Term) := Term.app 1 (.cons a (.cons b .nil))

variable {m : Meaning} {p : Program} {ρ : Valuation}
    {xs : List Int} {i : Int} {a b : Term}

theorem matchTotal (defs : workspace p = true) (law : Follows p m)
    (valid : Inside xs i)
    (left : ∀ u, @Term.val u p a ρ = row xs)
    (right : ∀ u, @Term.val u p b ρ = .int i) :
    @Term.sem m p (total a b) ρ = @Term.sem (interpretation p .total) p (total a b) ρ := by
  have idx := (List.getElem?_eq_some_iff.mp (workspaceDomain defs).choose_spec.choose_spec.1).choose
  have step : ∀ u, @Term.sem u p (total a b) ρ =
      (@Meaning.value u 1 [row xs,.int i], @Meaning.truth u 1 [row xs,.int i]) := by
    intro u
    simp only [Term.sem,Image.childrenNode]
    unfold Term.val at left right
    rw [left,right]
  obtain ⟨val,truth⟩ := agrees (t := .total) defs law 1 [row xs,.int i] idx ⟨xs,i,valid,rfl⟩
  rw [step,step (interpretation p .total)]
  exact Prod.ext val (propext truth)

def literal : (t : Term) → Option {xs : List Int // (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 255) ∧
    ∀ u p ρ, (@Term.val u p t ρ).children = xs.map Image.int}
  | .nil => some ⟨[],by simp⟩
  | .cons (.int x) tail => do
    if h : 0 ≤ x ∧ x ≤ 255 then
      let ⟨xs,hxs,same⟩ ← literal tail
      return ⟨x::xs,by simp [h,same]; exact hxs⟩
    else none
  | _ => none

def closed : Term → Bool
  | .cons (.node _ .list t) (.cons (.int n) .nil) =>
    (literal t).any fun xs => decide ((0 ≤ n ∧ n < Makoto.Seq.len xs.val) ∧ n < 8)
  | _ => false

theorem literalAgrees (defs : workspace p = true) (law : Follows p m)
    (ok : closed a = true) :
    @Term.sem m p (.app 1 a) ρ = @Term.sem (interpretation p .total) p (.app 1 a) ρ := by
  unfold closed at ok
  split at ok <;> try contradiction
  obtain ⟨⟨xs,hxs,same⟩,_,range⟩ := (Option.any_eq_true ..).mp ok
  have valid : BytesOK xs := by
    intro i lo hi
    have idx : i.toNat < xs.length := by unfold Makoto.Seq.len at hi; omega
    simpa only [Makoto.Seq.get,if_pos lo,List.getD,List.getElem?_eq_getElem idx,Option.getD_some]
      using hxs _ (List.getElem_mem idx)
  exact matchTotal defs law ⟨valid,of_decide_eq_true range⟩ (by simp [row,same]) (fun _ => rfl)

#print axioms matchTotal
#print axioms literalAgrees
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
