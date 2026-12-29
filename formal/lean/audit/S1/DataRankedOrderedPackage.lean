import DataRankedOrdered

/-! A model for a complete table supplies the interpretation
    premise in the package implication. The call, layering and
    generated proof checks are still required for correctness. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Ordered
open Schema Package
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def full (width n : Nat) (group later : Nat → Bool) : Supply.Check :=
  fun p pending u => check width n group later p u &&
    p.specFns.zipIdx.all (fun (_,i) => !pending i)

theorem sound (width n : Nat) (group later : Nat → Bool) :
    Supply.Sound (full width n group later) := by
  intro p pending u ok b
  obtain ⟨ready,noneLeft⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨M,sat⟩ := modeled ready
  refine ⟨M,fun i f xs hit _ => sat i f xs hit,?_⟩
  intro i needed
  obtain ⟨inside,yes⟩ := Bool.and_eq_true_iff.mp needed
  have bound : i < p.specFns.length := of_decide_eq_true inside
  have absent := List.all_eq_true.mp noneLeft (p.specFns[i],i)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound))
  simp [yes] at absent

variable {p : Program} {width n : Nat} {group later : Nat → Bool} {u : Plan}
    {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

theorem correct (ok : Supply.verifyAt (full width n group later) r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p :=
  Supply.correct (sound width n group later) ok

#print axioms sound
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Ordered
