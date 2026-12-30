import DataRankedBooleanFill
import DataRankedPrefix

/-! Reduce the existence problem for the whole table to its
    dependency prefix. All earlier interpretations are preserved,
    even when the new equations do not have unique solutions. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Positive
open Schema Prefix
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def cut (p : Program) (n : Nat) (group later : Nat → Bool) (u : Plan) : Bool :=
  decide (n ≤ p.specFns.length) && wide (part p n) == wide p &&
    (part p n).specFns.all (fun f => says (Prefix.fixed n) f.body) &&
    plan p (Prefix.fixed n) group later u

variable {p : Program} {n : Nat} {group later : Nat → Bool} {u : Plan} {M : Meaning}

theorem restrict (ok : cut p n group later u = true) (sat : Follows p M) :
    Follows (part p n) M := by
  simp only [cut,Bool.and_eq_true,beq_iff_eq] at ok
  exact (equations ok.1.1.2).mpr fun i f xs hit _ => sat i f xs hit

theorem extend (ok : cut p n group later u = true) (base : Follows (part p n) M) :
    ∃ m, Follows p m ∧ Same m M (Prefix.fixed n) := by
  simp only [cut,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨len,layout⟩,closed⟩,checked⟩ := ok
  obtain ⟨m,sat,kept⟩ := solve checked M
  have same : Same m M (Prefix.fixed n) := by
    intro i yes
    have inside : i < p.specFns.length := Nat.lt_of_lt_of_le (of_decide_eq_true yes) len
    exact kept i (Bool.and_eq_true_iff.mpr ⟨decide_eq_true inside,yes⟩)
  refine ⟨m,?_,same⟩
  intro i f xs hit
  cases yes : Prefix.fixed n i with
  | false => exact sat i f xs hit (by simp [Extend.rest,yes])
  | true =>
    obtain ⟨v,t⟩ := same i yes
    have atPrefix : (part p n).specFns[i]? = some f := selected.mpr ⟨hit,of_decide_eq_true yes⟩
    have known := List.all_eq_true.mp closed f (List.mem_of_getElem? atPrefix)
    rw [v,t,same.mean (p := p) f.body (.given f xs) known]
    exact (equations layout).mp base i f xs hit yes

theorem possible (ok : cut p n group later u = true) :
    (∃ m, Follows p m) ↔ ∃ b, Follows (part p n) b := by
  constructor
  · rintro ⟨m,sat⟩
    exact ⟨m,restrict ok sat⟩
  · rintro ⟨b,sat⟩
    obtain ⟨m,valid,_⟩ := extend ok sat
    exact ⟨m,valid⟩

#print axioms restrict
#print axioms extend
#print axioms possible
end Makoto.S1.Raw.Full.Goal.Ranked.Positive
