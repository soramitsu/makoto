import ArenaGenerate
import ProvenanceBook

/-!
Each occupied slab slot requires a different live block. The first
vacant slot is aligned, fits in the address space and cannot overlap
an allocation in another slot, even when the request fills its slot.
-/
namespace NativeProof.ProvenanceSlab
open Arena (Block)
open ArenaGenerate (slot Occupied choose)

def place (live : List Block) (_size : Nat) : Option Nat :=
  (choose live 0 80).map slot

private theorem count {live : List Block} {n : Nat}
    (full : ∀ i, i < n → Occupied live i) : n ≤ live.length := by
  induction n generalizing live with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨b, hb, pos⟩ := full n (Nat.lt_succ_self _)
    have rest : n ≤ (live.erase b).length := by
      apply ih
      intro i lt
      obtain ⟨a, ha, atSlot⟩ := full i (by omega)
      have ne : a ≠ b := by
        intro eq
        subst a
        unfold slot at pos atSlot
        omega
      exact ⟨a, (List.mem_erase_of_ne ne).mpr ha, atSlot⟩
    rw [List.length_erase_of_mem hb] at rest
    have := List.length_pos_of_mem hb
    omega

theorem supplies : ProvenanceBook.Supplies 80 384 place := by
  refine ⟨fun b => ∃ i, b.base = slot i ∧ b.size ≤ 384, ?_⟩
  intro live size serial valid room pos bound
  cases picked : choose live 0 80 with
  | none =>
    have all := ArenaGenerate.exhausted.mp picked
    exact (Nat.not_le.mpr room (count (fun i lt => all i (Nat.zero_le _) lt))).elim
  | some j =>
    obtain ⟨_, hi, vacant, _⟩ := ArenaGenerate.first picked
    refine ⟨slot j, by rw [place, picked]; rfl, ⟨j, rfl, bound⟩, ?_, ?_⟩
    · change 0 < slot j ∧ slot j % 8 = 0 ∧ 0 < size ∧ slot j + size ≤ 2^64
      unfold slot
      omega
    · intro a ha
      obtain ⟨i, base, small⟩ := valid a ha
      have ne : i ≠ j := by
        intro eq
        exact vacant ⟨a, ha, eq ▸ base⟩
      change slot j + size ≤ a.base ∨ a.base + a.size ≤ slot j
      unfold slot at base ⊢
      omega

run_cmd checkNativeProofAxioms ``supplies

end NativeProof.ProvenanceSlab
