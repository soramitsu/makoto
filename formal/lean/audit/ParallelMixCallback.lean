import audit.ParallelMixMemory

namespace Makoto.NativeLoops.MixLanes

abbrev WordMemory := Nat → Word
abbrev GroupValues := Nat → WordMemory → List Word

/-- Execute the callback at its original offset. Each group reads the memory
left by the preceding group. Once the scalar tail starts, it runs to the end. -/
def runCallback (dst : Nat) (eight one : GroupValues) (first count : Nat)
    (interleave : Bool) (fits : first + count ≤ total) (mem : WordMemory) : WordMemory :=
  if h : count = 0 then mem
  else if h8 : interleave = true ∧ 8 ≤ count then
    let next := commit dst (groupIndices first 8 (by omega : first + 8 ≤ total)) (eight first mem) mem
    runCallback (total := total) dst eight one (first + 8) (count - 8) true (by omega) next
  else
    let next := commit dst (groupIndices first 1 (by omega : first + 1 ≤ total)) (one first mem) mem
    runCallback (total := total) dst eight one (first + 1) (count - 1) false (by omega) next
termination_by count
decreasing_by all_goals omega

private theorem splitIndices (first n k : Nat) (fits : first + n ≤ total) (hk : k ≤ n) :
    groupIndices first n fits =
      groupIndices first k (by omega : first + k ≤ total) ++
      groupIndices (first + k) (n - k) (by omega : first + k + (n - k) ≤ total) := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [groupIndices]
  rw [List.ofFn_add]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Fin.ext
    simp [Nat.add_assoc]

/-- The final memory of a complete callback agrees at every address with
executing the same original index range in ascending order. -/
theorem callback_eq_sequential (dst : Nat) (eight one : GroupValues) (first count : Nat)
    (interleave : Bool) (fits : first + count ≤ total) (mem : WordMemory)
    (step : WordMemory → Fin total → WordMemory)
    (bulk : ∀ start (h : start + 8 ≤ total) m,
      commit dst (groupIndices start 8 h) (eight start m) m =
        (groupIndices start 8 h).foldl step m)
    (tail : ∀ start (h : start + 1 ≤ total) m,
      commit dst (groupIndices start 1 h) (one start m) m =
        (groupIndices start 1 h).foldl step m) :
    runCallback dst eight one first count interleave fits mem =
      (groupIndices first count fits).foldl step mem := by
  induction count using Nat.strongRecOn generalizing first interleave mem with
  | ind count ih =>
    rw [runCallback]
    split
    · subst count
      simp [groupIndices]
    · split
      · rename_i h8
        rw [ih (count - 8) (by omega), bulk, splitIndices first count 8 fits h8.2, List.foldl_append]
      · rw [ih (count - 1) (by omega), tail, splitIndices first count 1 fits (by omega), List.foldl_append]

private theorem cursor_offset {first count i total : Word}
    (fits : first.toNat + count.toNat ≤ total.toNat) (within : i ≤ count) :
    (first + i).toNat = first.toNat + i.toNat := by
  apply BitVec.toNat_add_of_lt
  have bound := BitVec.le_def.mp within
  have limit := total.isLt
  omega

/-- Each subscript in a group denotes its original source and destination word.
The local size_t addition and the offset from the start of the map are exact. -/
theorem callback_lane_offset {first count i total : Word} {width lane : Nat}
    (fits : first.toNat + count.toNat ≤ total.toNat)
    (groupFits : i.toNat + width ≤ count.toNat) (inGroup : lane < width) :
    (i + BitVec.ofNat 64 lane).toNat = i.toNat + lane ∧
    (first + (i + BitVec.ofNat 64 lane)).toNat = (first + i).toNat + lane ∧
    (first + (i + BitVec.ofNat 64 lane)).toNat < total.toNat := by
  have limit := count.isLt
  have totalLimit := total.isLt
  have laneFits : lane < 2^64 := by omega
  have laneNat : (BitVec.ofNat 64 lane).toNat = lane := Nat.mod_eq_of_lt laneFits
  have localExact : (i + BitVec.ofNat 64 lane).toNat = i.toNat + lane := by
    rw [BitVec.toNat_add_of_lt (by rw [laneNat]; omega), laneNat]
  have globalExact := cursor_offset fits
    (i := i + BitVec.ofNat 64 lane) (BitVec.le_def.mpr (by rw [localExact]; omega))
  have startExact := cursor_offset fits (i := i) (BitVec.le_def.mpr (by omega))
  exact ⟨localExact, by omega, by omega⟩

/-- A base pointer advanced by `first` words and subscripted by `i + lane`
accesses the corresponding word of the original map. -/
theorem callback_pointer_offset {first count i total : Word} {width lane : Nat}
    (fits : first.toNat + count.toNat ≤ total.toNat)
    (groupFits : i.toNat + width ≤ count.toNat) (inGroup : lane < width) :
    first.toNat + (i + BitVec.ofNat 64 lane).toNat = (first + i).toNat + lane := by
  have localExact := (callback_lane_offset fits groupFits inGroup).1
  have start := cursor_offset fits (i := i) (BitVec.le_def.mpr (by omega))
  omega

private def wordIndices (first count i total : Word) (width : Nat)
    (fits : first.toNat + count.toNat ≤ total.toNat)
    (groupFits : i.toNat + width ≤ count.toNat) : List (Fin total.toNat) :=
  List.ofFn (fun j : Fin width =>
    ⟨first.toNat + (i + BitVec.ofNat 64 j.val).toNat, by
      have localExact := (callback_lane_offset fits groupFits j.isLt).1
      have := j.isLt
      omega⟩)

private theorem wordIndices_eq (first count i total : Word) (width : Nat)
    (fits : first.toNat + count.toNat ≤ total.toNat)
    (groupFits : i.toNat + width ≤ count.toNat) :
    wordIndices first count i total width fits groupFits =
      groupIndices (first + i).toNat width (by
        have := cursor_offset fits (i := i) (BitVec.le_def.mpr (by omega))
        omega : (first + i).toNat + width ≤ total.toNat) := by
  unfold wordIndices groupIndices
  congr 1
  funext j
  exact Fin.ext (callback_pointer_offset fits groupFits j.isLt)

abbrev WordGroupValues := Word → Word → WordMemory → List Word

/-- Execute the two emitted loops with their 64-bit size_t guards and updates.
The callback pointers have already been advanced by first words. -/
def runWordCallback {total : Word} (dst : Nat) (eight one : WordGroupValues)
    (first count i : Word) (interleave : Bool)
    (fits : first.toNat + count.toNat ≤ total.toNat) (within : i ≤ count)
    (mem : WordMemory) : WordMemory :=
  if h8 : interleave = true ∧ 8 ≤ count - i then
    have guard := ((bulk_advance count i within).1).mp h8.2
    have advance := (bulk_advance count i within).2 h8.2
    have nextWithin : i + 8 ≤ count := BitVec.le_def.mpr (by omega)
    let next := commit dst (wordIndices first count i total 8 fits guard) (eight first i mem) mem
    runWordCallback dst eight one first count (i + 8) true fits nextWithin next
  else if h1 : i < count then
    have guard := BitVec.lt_def.mp h1
    have advance := tail_advance count i h1
    have nextWithin : i + 1 ≤ count := BitVec.le_def.mpr (by omega)
    let next := commit dst (wordIndices first count i total 1 fits guard) (one first i mem) mem
    runWordCallback dst eight one first count (i + 1) false fits nextWithin next
  else mem
termination_by count.toNat - i.toNat
decreasing_by all_goals omega

/-- The C cursor and remaining-count formulation pick the same groups, same
original indices, and same final memory, from every reachable loop head. -/
theorem wordCallback_eq_runCallback {total : Word} (dst : Nat) (word8 word1 : WordGroupValues)
    (eight one : GroupValues)
    (first count i : Word) (interleave : Bool)
    (fits : first.toNat + count.toNat ≤ total.toNat) (within : i ≤ count) (mem : WordMemory)
    (bulkValues : ∀ i m, i.toNat + 8 ≤ count.toNat → word8 first i m = eight (first + i).toNat m)
    (tailValues : ∀ i m, i.toNat + 1 ≤ count.toNat → word1 first i m = one (first + i).toNat m) :
    runWordCallback dst word8 word1 first count i interleave fits within mem =
      runCallback dst eight one (first.toNat + i.toNat) (count.toNat - i.toNat) interleave
        (by have := BitVec.le_def.mp within; omega : first.toNat + i.toNat + (count.toNat - i.toNat) ≤ total.toNat) mem := by
  fun_induction runWordCallback dst word8 word1 first count i interleave fits within mem
  case case1 i mode within mem bulk guard advance _ next ih =>
    have left : count.toNat - i.toNat ≠ 0 := by omega
    have takeEight : mode = true ∧ 8 ≤ count.toNat - i.toNat := ⟨bulk.1, by omega⟩
    rw [ih]
    symm
    rw [runCallback]
    simp only [dif_neg left, dif_pos takeEight, next, wordIndices_eq, bulkValues i mem guard,
      cursor_offset fits within]
    congr 1 <;> omega
  case case2 i mode within mem noBulk tail guard advance _ next ih =>
    have left : count.toNat - i.toNat ≠ 0 := by omega
    have skipEight : ¬ (mode = true ∧ 8 ≤ count.toNat - i.toNat) := by
      intro h
      exact noBulk ⟨h.1, (bulk_advance count i within).1.mpr (by omega)⟩
    rw [ih]
    symm
    rw [runCallback]
    simp only [dif_neg left, dif_neg skipEight, next, wordIndices_eq, tailValues i mem guard,
      cursor_offset fits within]
    congr 1 <;> omega
  case case3 i mode within mem noBulk done =>
    have same : count.toNat - i.toNat = 0 := by
      have stop : ¬ i.toNat < count.toNat := mt BitVec.lt_def.mpr done
      omega
    rw [runCallback, dif_pos same]

/-- At the emitted initial cursor i = 0 the two models execute the entire slice. -/
theorem wordCallback_from_zero {total : Word} (dst : Nat) (word8 word1 : WordGroupValues)
    (eight one : GroupValues)
    (first count : Word) (interleave : Bool) (fits : first.toNat + count.toNat ≤ total.toNat)
    (mem : WordMemory)
    (bulk : ∀ i m, i.toNat + 8 ≤ count.toNat → word8 first i m = eight (first + i).toNat m)
    (tail : ∀ i m, i.toNat + 1 ≤ count.toNat → word1 first i m = one (first + i).toNat m) :
    runWordCallback dst word8 word1 first count 0 interleave fits (BitVec.le_def.mpr (Nat.zero_le _)) mem =
      runCallback dst eight one first.toNat count.toNat interleave fits mem := by
  simpa using wordCallback_eq_runCallback dst word8 word1 eight one first count 0 interleave fits
    (BitVec.le_def.mpr (Nat.zero_le _)) mem bulk tail

open Lean in
run_cmd do
  for name in #[``callback_eq_sequential, ``callback_lane_offset, ``callback_pointer_offset,
      ``wordCallback_eq_runCallback, ``wordCallback_from_zero] do
    for dependency in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
        throwError "{name} depends on unadmitted assumption {dependency}"

end Makoto.NativeLoops.MixLanes
