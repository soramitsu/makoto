import audit.ParallelDispatchSource
import audit.ParallelChunkWords
import audit.ParallelMap
import Lean

/-! Correspondence for the C dispatch plan lifted by `parallel_dispatch.py`.
The plan starts with a positive grain. Dispatch's synchronous return, each
callback's execution exactly once, and the C memory model remain premises. -/
namespace Makoto.NativeLoops.DispatchAudit

theorem worker_matches {width : Nat} (count chunks chunk : BitVec width) :
    Source.worker count chunks chunk = chunkWords count chunks chunk := by
  rfl

theorem scalar_matches (count : BitVec 64) : Source.scalar count = (0, count) := by
  rfl

/-- The emitted Rust grain is only evaluated for a substantial map. Both its
divisor and the value passed to the C dispatcher are positive, and the latter
can be passed to a 64-bit `size_t` without truncation. -/
theorem emitted_grain_safe {isMap : Bool} {steps grain : Nat}
    (emitted : Source.grain isMap steps = some grain) :
    isMap = true ∧ 16 ≤ steps ∧ 0 < grain ∧ grain < 2 ^ 64 := by
  unfold Source.grain at emitted
  split at emitted
  · rename_i map
    split at emitted
    · rename_i enough
      have amount := Option.some.inj emitted
      refine ⟨map, enough, ?_, ?_⟩ <;> rw [← amount]
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 1024) (Nat.le_max_right ..)
      · have quotient := Nat.div_le_self 131072 steps
        have bonus : (if 131072 % steps = 0 then 0 else 1) ≤ 1 := by split <;> omega
        omega
    · contradiction
  · contradiction

/-- The production selector chooses dispatch precisely above the work threshold
on Apple. A successful choice is positive, at most 32 and at most the total. -/
theorem dispatch_matches (apple : Bool) (count grain : BitVec 64) :
    Source.dispatch apple count grain =
      if apple = true ∧ 4 ≤ count.toNat / grain.toNat then
        some (BitVec.ofNat 64 (min 32 (count.toNat / grain.toNat)))
      else none := by
  have four : (4 : BitVec 64).toNat = 4 := rfl
  have cap : (32 : BitVec 64).toNat = 32 := rfl
  simp only [Source.dispatch, BitVec.le_def, BitVec.lt_def, BitVec.toNat_udiv, four, cap]
  by_cases platform : apple = true
  · by_cases threshold : 4 ≤ count.toNat / grain.toNat
    · by_cases capped : 32 < count.toNat / grain.toNat
      · simp [platform, threshold, capped, Nat.min_eq_left (Nat.le_of_lt capped)]
      · simp [platform, threshold, capped, Nat.min_eq_right (Nat.le_of_not_lt capped)]
        apply BitVec.eq_of_toNat_eq
        have fits := Nat.lt_of_le_of_lt (Nat.div_le_self count.toNat grain.toNat) count.isLt
        simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt fits]
    · simp [platform, threshold]
  · simp [platform]

theorem selected_workers (apple : Bool) (count grain chunks : BitVec 64)
    (selected : Source.dispatch apple count grain = some chunks) :
    apple = true ∧ 4 ≤ chunks.toNat ∧ chunks.toNat ≤ 32 ∧ chunks.toNat ≤ count.toNat := by
  rw [dispatch_matches] at selected
  split at selected
  · rename_i chosen
    have countBound := Nat.div_le_self count.toNat grain.toNat
    have capBound : min 32 (count.toNat / grain.toNat) ≤ 32 := Nat.min_le_left ..
    have workBound : min 32 (count.toNat / grain.toNat) ≤ count.toNat / grain.toNat := Nat.min_le_right ..
    have fits : min 32 (count.toNat / grain.toNat) < 2 ^ 64 := by omega
    have exactCount := congrArg BitVec.toNat (Option.some.inj selected).symm
    simp [Nat.mod_eq_of_lt fits] at exactCount
    exact ⟨chosen.1, by omega, by omega, by omega⟩
  · contradiction

/-- Every callback index supplied by dispatch computes representable C word
operations, and its exclusive bound stays inside the original slice. -/
theorem worker_bounds (count chunks chunk : BitVec 64) (valid : chunk < chunks) :
    let (offset, length) := Source.worker count chunks chunk
    offset.toNat = first count.toNat chunks.toNat chunk.toNat ∧
    length.toNat = count.toNat / chunks.toNat + (if chunk.toNat < count.toNat % chunks.toNat then 1 else 0) ∧
    (offset + length).toNat = offset.toNat + length.toNat ∧
    offset.toNat + length.toNat ≤ count.toNat := by
  rw [worker_matches]
  obtain ⟨_, offset, length, exactEnd, bound, _, _⟩ := chunk_words_exact count chunks chunk valid
  exact ⟨offset, length, exactEnd, bound⟩

def visited (count chunks : BitVec 64) (k : Nat) : List Nat :=
  let (offset, length) := Source.worker count chunks (BitVec.ofNat 64 k)
  List.range' offset.toNat length.toNat

theorem visited_eq (count chunks : BitVec 64) {k : Nat} (valid : k < chunks.toNat) :
    visited count chunks k = chunkIndices count.toNat chunks.toNat k := by
  have fits : k < 2 ^ 64 := Nat.lt_trans valid chunks.isLt
  have wordK : (BitVec.ofNat 64 k).toNat = k := by simp [Nat.mod_eq_of_lt fits]
  have inside : BitVec.ofNat 64 k < chunks := by simpa [BitVec.lt_def, wordK] using valid
  obtain ⟨offset, length, _, _⟩ := worker_bounds count chunks (BitVec.ofNat 64 k) inside
  simp only [visited, chunkIndices, worker_matches, chunkWords]
  rw [offset, length, wordK]

private theorem same_flatMap {α β : Type} {f g : α → List β} (xs : List α)
    (equal : ∀ k ∈ xs, f k = g k) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [equal x (by simp), ih (fun k hk => equal k (List.mem_cons_of_mem x hk))]

theorem dispatch_covers (apple : Bool) (count grain chunks : BitVec 64)
    (selected : Source.dispatch apple count grain = some chunks)
    {workers : List Nat} (once : workers.Perm (List.range chunks.toNat)) :
    (workers.flatMap (visited count chunks)).Perm (List.range count.toNat) := by
  rw [same_flatMap workers (g := chunkIndices count.toNat chunks.toNat) (fun k hk =>
    visited_eq count chunks (List.mem_range.mp (once.mem_iff.mp hk)))]
  exact dispatched_indices (by have := (selected_workers apple count grain chunks selected).2.1; omega) once

/-- A successful checked scalar step on every input suffices for the concrete
C schedule to return the pointwise result in any worker order. -/
theorem checked_dispatch_post {α : Type} (eval : Nat → α → Option α)
    (post initial : Nat → α) (apple : Bool) (count grain chunks : BitVec 64)
    (selected : Source.dispatch apple count grain = some chunks)
    {workers schedule : List Nat} (once : workers.Perm (List.range chunks.toNat))
    (order : schedule.Perm (workers.flatMap (visited count chunks)))
    (proved : ∀ i < count.toNat, eval i (initial i) = some (post i)) :
    schedule.foldlM (checkedStore eval) initial =
      some (fun x => if x < count.toNat then post x else initial x) := by
  have interleaving := order.trans (dispatch_covers apple count grain chunks selected once)
  apply dispatched_checked_post eval post initial (chunks := 1)
    (workers := List.range 1) (by decide) List.Perm.rfl _ proved
  exact interleaving.trans (dispatched_indices (chunks := 1) (by decide) List.Perm.rfl).symm

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``worker_matches, ``scalar_matches, ``emitted_grain_safe, ``dispatch_matches,
      ``worker_bounds, ``dispatch_covers, ``checked_dispatch_post] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do throwError "{name} uses unadmitted assumption {dependency}"

end Makoto.NativeLoops.DispatchAudit
