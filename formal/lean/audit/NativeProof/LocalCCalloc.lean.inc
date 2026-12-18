import LocalCMoveSites

/-!
System fixture fresh(n) calls calloc(1,n). On its granted path an
allocator chooses an address. Its range must be free in the prior map.
From this single-map condition derive the separation required by memcpy,
the initialized zero image, and survival of every prior live allocation.
The allocator's address choice and object provenance remain inputs.
-/
namespace NativeProof.LocalCCalloc
open LocalCFrame (Memory Visible Action Byte Effect plan install evaluate inside target)
open LocalCMove (Public Readable Valid)
open LocalCMoveSites (Allocation copyWidth)

structure Grant (v : Visible) (m : Memory) (d n : Nat) : Prop where
  base : d ≠ 0
  nonempty : n ≠ 0
  bound : d+n < 2^64
  exposed : Public v d n
  unused : ∀ i, i < n → m (d+i) = .freed

def reserve (d n : Nat) : Effect := plan (.allocate d n) []
def reserved (m : Memory) (d n : Nat) := install m (.allocate d n) (reserve d n)
def clear (d n : Nat) : Action := .store d (List.replicate n 0)
def zero (d n : Nat) : Effect := plan (clear d n) []
def granted (m : Memory) (d n : Nat) := install (reserved m d n) (clear d n) (zero d n)

variable {m : Memory} {v : Visible} {d n s w : Nat}

private theorem allocated (m : Memory) (d n : Nat) (i : Nat) (hi : i < n) :
    reserved m d n (d+i) = .uninit := by
  simp [reserved, install, inside, target, reserve, plan, hi]

theorem calloc (grant : Grant v m d n) :
    evaluate m (.allocate d n) = some (reserve d n) ∧
    evaluate (reserved m d n) (clear d n) = some (zero d n) ∧
    (∀ i, i < n → granted m d n (d+i) = .byte 0) ∧
    (∀ i, (i < d ∨ d+n ≤ i) → granted m d n i = m i) := by
  have free : (LocalCFrame.window m ⟨d,n⟩).all (LocalCFrame.writable (.allocate d n)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp hc
    simp [LocalCFrame.writable, grant.unused _ (List.mem_range.mp bound)]
  have live : (LocalCFrame.window (reserved m d n) ⟨d,n⟩).all
      (LocalCFrame.writable (.store d (List.replicate n 0))) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp hc
    simp [LocalCFrame.writable, allocated _ _ _ _ (List.mem_range.mp bound)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evaluate, LocalCFrame.legal, LocalCFrame.source, target, free, plan, reserve]
    simp [LocalCFrame.window]
  · simp [evaluate, LocalCFrame.legal, LocalCFrame.source, clear, target, live, plan, zero]
    simp [LocalCFrame.window]
  · intro i hi
    simp [granted, install, inside, target, clear, zero, plan, hi]
  · intro i outside
    have miss : ¬(d ≤ i ∧ i < d+n) := by omega
    simp [granted, reserved, install, inside, target, clear, miss]

theorem separate (nonempty : 0 < w) (old : Allocation v m s w) (grant : Grant v m d n) :
    d+n ≤ s ∨ s+w ≤ d := by
  apply Decidable.byContradiction
  intro overlap
  have occupiedNew := grant.nonempty
  by_cases order : d ≤ s
  · have free := grant.unused (s-d) (by omega)
    rw [Nat.add_sub_of_le order] at free
    exact old.live 0 (by omega) (by simpa using free)
  · have occupied := old.live (d-s) (by omega)
    rw [Nat.add_sub_of_le (by omega : s ≤ d)] at occupied
    exact occupied (by simpa using grant.unused 0 (by omega))

theorem previous (nonempty : 0 < w) (old : Allocation v m s w) (grant : Grant v m d n) :
    ∀ i, i < w → granted m d n (s+i) = m (s+i) := by
  intro i hi
  have apart := separate nonempty old grant
  exact (calloc grant).2.2.2 _ (by omega)

theorem growth {oldSize newSize : UInt64} (nonempty : 0 < oldSize.toNat)
    (old : Allocation v m s oldSize.toNat) (items : Readable m s oldSize.toNat)
    (grant : Grant v m d newSize.toNat) (limit : newSize ≤ 384) :
    Valid v (granted m d newSize.toNat) d s (copyWidth oldSize newSize) false := by
  have prev := previous nonempty old grant
  have original : Allocation v (granted m d newSize.toNat) s oldSize.toNat := by
    refine ⟨old.nonnull, old.bound, old.exposed, ?_⟩
    intro i hi
    rw [prev i hi]
    exact old.live i hi
  have input : Readable (granted m d newSize.toNat) s oldSize.toNat := by
    intro i hi
    rw [prev i hi]
    exact items i hi
  have fresh : Allocation v (granted m d newSize.toNat) d newSize.toNat := by
    refine ⟨grant.base, grant.bound, grant.exposed, ?_⟩
    intro i hi
    rw [(calloc grant).2.2.1 i hi]
    nofun
  exact LocalCMoveSites.growth original fresh input (separate nonempty old grant) limit

private def heap : Memory
  | 1 => .byte 17
  | 2 => .uninit
  | _ => .freed

theorem controls :
    (evaluate heap (.allocate 3 2)).isSome = true ∧
    evaluate heap (.allocate 0 2) = none ∧
    evaluate heap (.allocate 2 2) = none ∧
    granted heap 3 2 1 = .byte 17 ∧ granted heap 3 2 2 = .uninit ∧
    granted heap 3 2 3 = .byte 0 ∧ granted heap 3 2 4 = .byte 0 ∧
    granted heap 3 2 5 = .freed := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``calloc
  checkNativeProofAxioms ``separate
  checkNativeProofAxioms ``previous
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``controls

end NativeProof.LocalCCalloc
