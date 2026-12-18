import LocalCMove

/-!
The two call sites wrapped by transfer_copy. The direct table ABI has
eight-byte size_t and uint64_t, 48-byte entries and at most eight entries
per bucket. Both ranges in mk_fn32 belong to one array. mk_heap_realloc
uses distinct live allocations when it selects its copy branch.
-/
namespace NativeProof.LocalCMoveSites
open LocalCFrame (Memory Visible evaluate install inside target)
open LocalCMove (Valid Readable Writable Public primitive effect)

structure Allocation (v : Visible) (m : Memory) (base size : Nat) : Prop where
  nonnull : base ≠ 0
  bound : base + size < 2^64
  exposed : Public v base size
  live : Writable m base size

variable {v : Visible} {m : Memory} {base d s : Nat}
    {len cap pos oldSize newSize : UInt64}

-- The address formation uses scaled pointer addition. The count uses
-- fixed-width unsigned subtraction and multiplication.
def entry (base : Nat) (index : UInt64) := base + index.toNat * 48

def count (len pos : UInt64) := ((len - pos - 1) * 48).toNat

theorem geometry (base : Nat) (hit : pos < len) (room : len ≤ cap) (limit : cap ≤ 8) :
    entry base (pos+1) = entry base pos + 48 ∧
    count len pos = (len.toNat - pos.toNat - 1) * 48 ∧
    entry base (pos+1) + count len pos = entry base len ∧
    (entry base (pos+1) = entry base cap ↔ count len pos = 0 ∧ len = cap) := by
  have lp := UInt64.lt_iff_toNat_lt.mp hit
  have lc := UInt64.le_iff_toNat_le.mp room
  have lim : cap.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp limit
  have sub := UInt64.toNat_sub_of_le len pos (UInt64.le_of_lt hit)
  have positive : 1 ≤ len - pos := by
    rw [UInt64.le_iff_toNat_le, sub, UInt64.toNat_one]
    omega
  have width : count len pos = (len.toNat - pos.toNat - 1) * 48 := by
    unfold count
    rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ positive, sub, UInt64.toNat_one,
      show (48 : UInt64).toNat = 48 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [width, ← UInt64.toNat_inj (a := len) (b := cap)]
  simp only [entry, UInt64.toNat_add, UInt64.toNat_one,
    Nat.mod_eq_of_lt (show pos.toNat + 1 < 2^64 by omega)]
  have exactTail : pos.toNat + 1 + (len.toNat - pos.toNat - 1) = len.toNat := by
    rw [Nat.sub_sub, Nat.add_sub_of_le lp]
  refine ⟨by omega, True.intro, ?_, ?_⟩
  · rw [Nat.add_assoc, ← Nat.add_mul, exactTail]
  · constructor
    · intro equal
      have h : pos.toNat + 1 = cap.toNat := by omega
      have last : len.toNat = cap.toNat := Nat.le_antisymm lc (h ▸ lp)
      rw [Nat.sub_sub, h, last, Nat.sub_self]
      simp
    · rintro ⟨empty, last⟩
      have tail : len.toNat - pos.toNat - 1 = 0 := by omega
      rw [tail, Nat.add_zero, last] at exactTail
      rw [exactTail]

theorem shift (a : Allocation v m base (cap.toNat*48))
    (items : Readable m base (len.toNat*48)) (hit : pos < len)
    (room : len ≤ cap) (limit : cap ≤ 8) :
    Valid v m (entry base pos) (entry base (pos+1)) (count len pos) true := by
  obtain ⟨step, width, endEq, _⟩ := geometry base hit room limit
  have head : 0 < base := Nat.pos_of_ne_zero a.nonnull
  have bound := a.bound
  have capBound : cap.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp limit
  have lenBound := UInt64.le_iff_toNat_le.mp room
  have endBound : entry base len = base + len.toNat*48 := rfl
  have begin : entry base pos = base + pos.toNat*48 := rfl
  have next : entry base (pos+1) = base + (pos+1).toNat*48 := rfl
  constructor
  · intro i hi
    rw [next, Nat.add_assoc]
    exact a.exposed _ (by omega)
  · intro i hi
    rw [begin, Nat.add_assoc]
    exact a.exposed _ (by omega)
  · intro i hi
    rw [next, Nat.add_assoc]
    exact items _ (by omega)
  · intro i hi
    rw [begin, Nat.add_assoc]
    exact a.live _ (by omega)
  · intro bad
    contradiction
  all_goals omega

-- Every remaining byte in the shortened vector has a source in the
-- original vector. Even on overlap, no byte comes from an earlier write.
theorem shiftedBytes (a : Allocation v m base (cap.toNat*48))
    (items : Readable m base (len.toNat*48)) (hit : pos < len)
    (room : len ≤ cap) (limit : cap ≤ 8) :
    let d := entry base pos
    let s := entry base (pos+1)
    let n := count len pos
    let final := install m (.move d s n true) (effect m d s n true)
    ∀ k, k < (len-1).toNat * 48 → ∃ b,
      m (base + (if k < pos.toNat*48 then k else k + 48)) = .byte b ∧
      final (base+k) = .byte b := by
  intro dst src n final k hk
  have lenPos := UInt64.lt_iff_toNat_lt.mp hit
  have one : 1 ≤ len := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_one] at hk
  have copy := primitive (shift a items hit room limit)
  obtain ⟨step, width, _, _⟩ := geometry base hit room limit
  have dest : dst = base + pos.toNat*48 := rfl
  split
  · rename_i before
    obtain ⟨b, original⟩ := items k (by omega)
    have outside : ¬ inside (target (.move dst src n true)) (base+k) := by
      simp only [inside, target]
      omega
    refine ⟨b, original, ?_⟩
    simp only [final, install, if_neg outside, original]
  · rename_i after
    let i := k - pos.toNat * 48
    have inRange : i < count len pos := by unfold i; omega
    obtain ⟨b, original, now⟩ := (LocalCFrame.snapshot copy).2 i inRange
    have atDst : entry base pos + i = base+k := by unfold entry i; omega
    have atSrc : entry base (pos+1) + i = base + (k+48) := by omega
    rw [atSrc] at original
    rw [atDst] at now
    exact ⟨b, original, now⟩

-- The original conditional has a strict comparison and chooses newSize
-- on equality. Both arms fit the size_t cast without changing the value.
def copyWidth (oldSize newSize : UInt64) :=
  (if oldSize < newSize then oldSize else newSize).toNat

theorem widthBounds (oldSize newSize : UInt64) :
    copyWidth oldSize newSize ≤ oldSize.toNat ∧ copyWidth oldSize newSize ≤ newSize.toNat := by
  unfold copyWidth
  split
  · rename_i smaller
    exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp smaller)⟩
  · rename_i larger
    exact ⟨UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp larger), Nat.le_refl _⟩

theorem growth (old : Allocation v m s oldSize.toNat) (fresh : Allocation v m d newSize.toNat)
    (items : Readable m s oldSize.toNat)
    (distinct : d+newSize.toNat ≤ s ∨ s+oldSize.toNat ≤ d) (limit : newSize ≤ 384) :
    Valid v m d s (copyWidth oldSize newSize) false := by
  obtain ⟨a, b⟩ := widthBounds oldSize newSize
  have capBound : newSize.toNat ≤ 384 := UInt64.le_iff_toNat_le.mp limit
  have oldBound := old.bound
  have newBound := fresh.bound
  exact {
    source := fun i hi => old.exposed i (Nat.lt_of_lt_of_le hi a)
    target := fun i hi => fresh.exposed i (Nat.lt_of_lt_of_le hi b)
    input := fun i hi => items i (Nat.lt_of_lt_of_le hi a)
    output := fun i hi => fresh.live i (Nat.lt_of_lt_of_le hi b)
    separate := fun _ => by omega
    src := old.nonnull, dst := fresh.nonnull
    srcEnd := by omega, dstEnd := by omega, width := by omega
  }

private def memory : Memory
  | 1 => .byte 1
  | 2 => .byte 2
  | 3 => .byte 3
  | 4 => .uninit
  | _ => .freed

private def run (d s n : Nat) (overlap : Bool) :=
  (evaluate memory (.move d s n overlap)).map (fun e => e.reads)

theorem controls :
    count 4 1 = 96 ∧ count 8 7 = 0 ∧ entry 128 (7+1) = 512 ∧
    copyWidth 96 192 = 96 ∧ copyWidth 192 96 = 96 ∧ copyWidth 48 48 = 48 ∧
    run 1 2 2 true = some [2,3] ∧ run 2 1 3 true = some [1,2,3] ∧
    run 1 2 2 false = none ∧ run 2 1 3 false = none ∧
    run 4 1 1 false = some [1] ∧ run 1 4 1 true = none ∧
    run 1 5 0 true = some [] ∧ run 1 5 1 true = none ∧ run 5 1 1 true = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``geometry
  checkNativeProofAxioms ``shift
  checkNativeProofAxioms ``shiftedBytes
  checkNativeProofAxioms ``widthBounds
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``controls

end NativeProof.LocalCMoveSites
