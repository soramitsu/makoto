import audit.ParallelChunkWords
import audit.ParallelGuardSource
import Lean

/-! The extracted wrappers guard the exact byte count and every input slot
before dispatch. This uses eight-byte `uint64_t` and equally wide 64-bit
`size_t` and `uintptr_t`. It assumes that the addresses represent aligned live
objects on a flat target and that their integer distances reflect byte
distances. Pointer provenance, the callback's pointwise semantics, and the
runtime's synchronous join remain premises. -/
namespace Makoto.NativeLoops.GuardAudit

private theorem guard_exact (count d s : BitVec 64)
    (pass : ¬ (d ≠ s ∧ (if d > s then d - s else s - d) < count * 8)) :
    d = s ∨ count * 8 ≤ (if d > s then d - s else s - d) := by
  by_cases same : d = s
  · exact Or.inl same
  · exact Or.inr (BitVec.not_lt.mp (fun overlap => pass ⟨same, overlap⟩))

/-- The caller subtracts only after checking the common start and all ends. -/
theorem slice_range (first end_ length : BitVec 64) (any : first < end_)
    (fits : end_ ≤ length) :
    first.toNat + (end_ - first).toNat ≤ length.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt (BitVec.lt_def.mp any)))]
  have order := BitVec.lt_def.mp any
  have bound := BitVec.le_def.mp fits
  omega

theorem scalar_independent (count d : BitVec 64) (source : Fin 1 → BitVec 64)
    {dst : Nat} {src : Fin 1 → Nat}
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (source k).toNat = src k * 8)
    (passed : Source.scalar count d source) :
    MultiMap.Independent dst src count.toNat := by
  have fits : count ≤ BitVec.allOnes 64 / 8 := BitVec.not_lt.mp passed.1
  apply MultiMap.of_machine_byte_guard count 8 d source (by decide) fits destAddress srcAddress
  intro slot
  have zero : slot = 0 := Fin.ext (by have := slot.isLt; omega)
  subst slot
  exact guard_exact count d (source 0) passed.2

theorem paired_independent (count d : BitVec 64) (source : Fin 2 → BitVec 64)
    {dst : Nat} {src : Fin 2 → Nat}
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (source k).toNat = src k * 8)
    (passed : Source.paired count d source) :
    MultiMap.Independent dst src count.toNat := by
  have fits : count ≤ BitVec.allOnes 64 / 8 := BitVec.not_lt.mp passed.1
  apply MultiMap.of_machine_byte_guard count 8 d source (by decide) fits destAddress srcAddress
  intro slot
  have cases : slot.val = 0 ∨ slot.val = 1 := by have := slot.isLt; omega
  rcases cases with first | second
  · have zero : slot = 0 := Fin.ext first
    subst slot
    exact guard_exact count d (source 0) passed.2.1
  · have one : slot = 1 := Fin.ext second
    subst slot
    exact guard_exact count d (source 1) passed.2.2

/-- A permutation supplied by the verified worker schedule gives the scalar
memory result for the concrete two-input guard, including exact in-place use. -/
theorem paired_order {α : Type} (count d : BitVec 64) (source : Fin 2 → BitVec 64)
    {dst : Nat} {src : Fin 2 → Nat}
    (destAddress : d.toNat = dst * 8) (srcAddress : ∀ k, (source k).toNat = src k * 8)
    (passed : Source.paired count d source)
    (f : Fin count.toNat → (Fin 2 → α) → α) (mem : Nat → α)
    {schedule : List (Fin count.toNat)} (order : schedule.Perm (List.finRange count.toNat)) :
    schedule.foldl (MultiMap.step dst src f) mem =
      (List.finRange count.toNat).foldl (MultiMap.step dst src f) mem :=
  MultiMap.order_independent (paired_independent count d source destAddress srcAddress passed)
    f order mem

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``slice_range, ``scalar_independent, ``paired_independent, ``paired_order] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} uses unadmitted assumption {dependency}"

end Makoto.NativeLoops.GuardAudit
