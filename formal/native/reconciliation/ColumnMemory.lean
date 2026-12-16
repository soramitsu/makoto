import Wrapper
import Machine

/-!
Input memory for both NiuePay batch bodies. Each base points to the start
of a backing column, before the wrapper selects its range. The source
relation fixes individual bytes at mathematical offsets. Physical loads
use 64-bit pointer arithmetic twice, then read one or eight bytes.
-/
namespace NiuePay.A64.ColumnMemory
open NiuePay.Batch

abbrev Byte := BitVec 8
abbrev Memory := Word → Option Byte
abbrev Bases := Nat → Word

def offset (p : Word) (i : Nat) : Word := p + BitVec.ofNat 64 i

def lane (x : Word) (i : Nat) : Byte := x.extractLsb' (8 * i) 8

/-- Missing bytes make the load fail, including the most significant byte. -/
def read64 (m : Memory) (p : Word) : Option Word := do
  let b0 ← m (offset p 0)
  let b1 ← m (offset p 1)
  let b2 ← m (offset p 2)
  let b3 ← m (offset p 3)
  let b4 ← m (offset p 4)
  let b5 ← m (offset p 5)
  let b6 ← m (offset p 6)
  let b7 ← m (offset p 7)
  return b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem littleEndian {m : Memory} {p x : Word}
    (bytes : ∀ i, i < 8 → m (offset p i) = some (lane x i)) :
    read64 m p = some x := by
  unfold read64
  rw [bytes 0 (by decide), bytes 1 (by decide), bytes 2 (by decide),
      bytes 3 (by decide), bytes 4 (by decide), bytes 5 (by decide),
      bytes 6 (by decide), bytes 7 (by decide)]
  change some (lane x 7 ++ lane x 6 ++ lane x 5 ++ lane x 4 ++ lane x 3 ++
               lane x 2 ++ lane x 1 ++ lane x 0) = some x
  unfold lane
  repeat' (rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'] <;> try rfl)
  exact congrArg some BitVec.extractLsb'_eq_self

-- The two byte columns are kind and flags. The middle six use 64-bit limbs.
def wide (c : Nat) : Bool := 0 < c && c < 7

def rowByte (r : Row) (c i : Nat) : Byte :=
  match c with
  | 0 => r.k
  | 1 => lane r.s i
  | 2 => lane r.c i
  | 3 => lane r.w i
  | 4 => lane r.n i
  | 5 => lane r.ac i
  | 6 => lane r.af i
  | _ => r.f

structure Region where
  base : Word
  size : Nat

def Region.stop (r : Region) := r.base.toNat + r.size

def Region.contains (r : Region) (p : Word) :=
  r.base.toNat ≤ p.toNat ∧ p.toNat < r.stop

def Region.separate (a b : Region) :=
  a.stop ≤ b.base.toNat ∨ b.stop ≤ a.base.toNat

def column (base : Bases) (n : Lengths) (c : Nat) : Region :=
  ⟨base c, n.kind.toNat * stride (wide c)⟩

/-- The one-past pointer must fit, even when the selected suffix is empty.
The wrapper guard supplies equal lengths for the other seven columns. -/
structure Backing (m : Memory) (base : Bases) (n : Lengths) (rows : List Row) : Prop where
  size : rows.length = n.kind.toNat
  fits : ∀ c, c < 8 → (column base n c).stop < 2^64
  aligned : ∀ c, c < 8 → (base c).toNat % stride (wide c) = 0
  initialized : ∀ k r, rows[k]? = some r → ∀ c, c < 8 → ∀ i, i < stride (wide c) →
    m (BitVec.ofNat 64 ((base c).toNat + k * stride (wide c) + i)) = some (rowByte r c i)

def pointer (base : Bases) (lo j : Word) (c : Nat) : Word :=
  address (address (base c) lo (wide c)) j (wide c)

/-- Every physical byte address agrees with the unbounded integer address,
including the last lane, and lies in this column's own backing object. -/
def Located (base : Bases) (n : Lengths) (lo j : Word) (c : Nat) : Prop :=
  let p := pointer base lo j c
  let width := stride (wide c)
  p.toNat % width = 0 ∧
  ∀ i, i < width →
    (offset p i).toNat = (base c).toNat + (lo.toNat + j.toNat) * width + i ∧
    (column base n c).contains (offset p i)

variable {m : Memory} {base : Bases} {n : Lengths} {rows : List Row} {lo hi j : Word}

theorem located (backing : Backing m base n rows)
    (good : validRange n lo hi) (lt : j.toNat < (hi - lo).toNat) (c : Nat) (hc : c < 8) :
    Located base n lo j c := by
  have fits := backing.fits c hc
  obtain ⟨pos, bound⟩ := (good.addresses (base c) (wide c) fits).2 j lt
  change (pointer base lo j c).toNat = _ at pos
  change (pointer base lo j c).toNat + _ ≤ (column base n c).stop at bound
  constructor
  · dsimp only
    rw [pos, Nat.add_mod, backing.aligned c hc, Nat.mul_mod_left, Nat.zero_add, Nat.zero_mod]
  · intro i hi'
    have noWrap : (pointer base lo j c).toNat + i < 2^64 := by omega
    have exactAddr : (offset (pointer base lo j c) i).toNat =
        (pointer base lo j c).toNat + i := by
      rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt noWrap]
    refine ⟨by rw [exactAddr, pos], ?_⟩
    rw [Region.contains, exactAddr]
    change (base c).toNat ≤ _ ∧ _
    omega

private theorem bytesAt {r : Row} (backing : Backing m base n rows)
    (row : rows[lo.toNat + j.toNat]? = some r) (c : Nat) (hc : c < 8)
    (inside : Located base n lo j c) (i : Nat) (lt : i < stride (wide c)) :
    m (offset (pointer base lo j c) i) = some (rowByte r c i) := by
  obtain ⟨addr, _⟩ := inside.2 i lt
  rw [← backing.initialized _ _ row c hc i lt, ← addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def readRow (m : Memory) (base : Bases) (lo j : Word) : Option Row := do
  let p := pointer base lo j
  return ⟨← m (p 0), ← read64 m (p 1), ← read64 m (p 2), ← read64 m (p 3),
          ← read64 m (p 4), ← read64 m (p 5), ← read64 m (p 6), ← m (p 7)⟩

/-- Only the element width of the designated column is permitted. -/
def readCell (m : Memory) (base : Bases) (lo j : Word) (narrow : Bool) (c : Nat) :
    Option Cell :=
  if c < 8 ∧ narrow ≠ wide c then
    let p := pointer base lo j c
    if narrow then (m p).map Cell.byte else (read64 m p).map Cell.word
  else none

structure Reads (m : Memory) (base : Bases) (n : Lengths) (rows : List Row)
    (lo hi j : Word) (r : Row) : Prop where
  source : rows[lo.toNat + j.toNat]? = some r
  selected : (selection rows lo hi)[j.toNat]? = some r
  inside : ∀ c, c < 8 → Located base n lo j c
  read : readRow m base lo j = some r
  elementEq : ∀ narrow c, readCell m base lo j narrow c = element r narrow c

theorem selectedRow (backing : Backing m base n rows)
    (good : validRange n lo hi) (lt : j.toNat < (hi - lo).toNat) :
    ∃ r, Reads m base n rows lo hi j r := by
  have lt' := lt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1)] at lt'
  have present : lo.toNat + j.toNat < rows.length := by
    have high := good.2.2.1
    rw [backing.size]
    omega
  let r := rows[lo.toNat + j.toNat]
  have source : rows[lo.toNat + j.toNat]? = some r := List.getElem?_eq_getElem present
  have inside := located backing good lt
  have bytes := fun c hc => bytesAt backing source c hc (inside c hc)
  have k : m (pointer base lo j 0) = some r.k := by
    simpa [offset, rowByte] using bytes 0 (by decide) 0 (by decide)
  have s : read64 m (pointer base lo j 1) = some r.s := littleEndian (bytes 1 (by decide))
  have c : read64 m (pointer base lo j 2) = some r.c := littleEndian (bytes 2 (by decide))
  have w : read64 m (pointer base lo j 3) = some r.w := littleEndian (bytes 3 (by decide))
  have n' : read64 m (pointer base lo j 4) = some r.n := littleEndian (bytes 4 (by decide))
  have ac : read64 m (pointer base lo j 5) = some r.ac := littleEndian (bytes 5 (by decide))
  have af : read64 m (pointer base lo j 6) = some r.af := littleEndian (bytes 6 (by decide))
  have f : m (pointer base lo j 7) = some r.f := by
    simpa [offset, rowByte] using bytes 7 (by decide) 0 (by decide)
  refine ⟨r, source, ?_, inside, ?_, ?_⟩
  · rw [selection, List.getElem?_take_of_lt lt', List.getElem?_drop, source]
  · simp [readRow, k, s, c, w, n', ac, af, f]
  · intro narrow col
    match col with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      cases narrow <;> simp [readCell, wide, k, s, c, w, n', ac, af, f, element]
    | col + 8 =>
      cases narrow <;> simp [readCell, element, show ¬col + 8 < 8 by omega]

/-- Replace a tagged indexed load by the physical byte read at exactly the
selected index. A mismatched width or column remains a failed transition. -/
theorem indexedTransfer (backing : Backing m base n rows)
    (good : validRange n lo hi) (lt : j.toNat < (hi - lo).toNat)
    {r : Row} (row : (selection rows lo hi)[j.toNat]? = some r)
    (ctx : Context) (s : CPU) (narrow : Bool) (dst a b col : Nat)
    (atRow : ctx.row = some (j, r)) (data : s.x a = .data col) (index : s.x b = .index) :
    transfer ctx s (.indexed narrow dst a b) =
      (readCell m base lo j narrow col).map (s.put dst) := by
  obtain ⟨actual, reads⟩ := selectedRow backing good lt
  have eq := Option.some.inj (row.symm.trans reads.selected)
  subst actual
  simp only [transfer, atRow, data, index, reads.elementEq]
  cases element r narrow col <;> rfl

def totalsArea (p : Word) : Region := ⟨p, 96⟩

def frameArea (layout : Layout) (sp : Word) : Region :=
  ⟨sp - BitVec.ofNat 64 layout.frameSize, layout.frameSize⟩

theorem frameExact {layout : Layout} {sp : Word} (room : layout.frameSize ≤ sp.toNat) :
    (frameArea layout sp).stop = sp.toNat := by
  have width : layout.frameSize < 2^64 := by cases layout <;> decide
  have decode : (BitVec.ofNat 64 layout.frameSize).toNat = layout.frameSize :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt width)
  have le : BitVec.ofNat 64 layout.frameSize ≤ sp :=
    BitVec.le_def.mpr (by rw [decode]; exact room)
  unfold frameArea Region.stop
  dsimp only
  rw [BitVec.toNat_sub_of_le le, decode, Nat.sub_add_cancel room]

structure Separation (base : Bases) (n : Lengths)
    (layout : Layout) (totals sp : Word) : Prop where
  totalsFit : (totalsArea totals).stop ≤ 2^64
  frameFit : layout.frameSize ≤ sp.toNat
  separate : ∀ c, c < 8 →
    (column base n c).separate (totalsArea totals) ∧
    (column base n c).separate (frameArea layout sp)

/-- Localization of writes is an explicit assumption on two memory snapshots.
Any sequence of writes within the private frame and the 96-byte totals area
is allowed, including overwrites, partial stores and a full writeback. -/
structure LocalWrites (m m' : Memory) (base : Bases) (n : Lengths)
    (layout : Layout) (totals sp : Word) : Prop extends Separation base n layout totals sp where
  localize : ∀ p, m' p ≠ m p →
    (totalsArea totals).contains p ∨ (frameArea layout sp).contains p

private theorem exclusive {a b : Region} {p : Word}
    (sep : a.separate b) (ha : a.contains p) (hb : b.contains p) : False := by
  unfold Region.separate at sep
  unfold Region.contains at ha hb
  omega

/-- Every original column byte survives, including bytes outside the selected range. -/
theorem afterWrites (backing : Backing m base n rows)
    {m' : Memory} {layout : Layout} {totals sp : Word}
    (writes : LocalWrites m m' base n layout totals sp) : Backing m' base n rows := by
  refine ⟨backing.size, backing.fits, backing.aligned, ?_⟩
  intro k r row c hc i lt
  let p := BitVec.ofNat 64 ((base c).toNat + k * stride (wide c) + i)
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp row
  rw [backing.size] at hk
  have bound := Nat.mul_le_mul_right (stride (wide c)) (show k + 1 ≤ n.kind.toNat from hk)
  rw [Nat.succ_mul] at bound
  have fits := backing.fits c hc
  change (base c).toNat + n.kind.toNat * stride (wide c) < 2^64 at fits
  have inside : (column base n c).contains p := by
    simp only [Region.contains, column, Region.stop, p, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have unchanged : m' p = m p := by
    by_cases diff : m' p = m p
    · exact diff
    apply False.elim
    obtain ⟨totalsSep, stackSep⟩ := writes.separate c hc
    rcases writes.localize p diff with h | h
    · exact exclusive totalsSep inside h
    · exact exclusive stackSep inside h
  exact unchanged.trans (backing.initialized k r row c hc i lt)

def storeArea (s : CPU) (reg : Nat) (totals sp : Word) : Region :=
  if reg == 31 then frameArea s.layout sp else totalsArea totals

private theorem storeBound {s t : CPU} {reg off : Nat} {v : Cell} (tp sp : Word)
    (ok : store s reg off v = some t) : off + 8 ≤ (storeArea s reg tp sp).size := by
  by_cases ready : initialized v = true
  · by_cases stack : reg = 31
    · simp [store, guard, ready, stack] at ok
      split at ok
      · have size : s.layout.frameSize % 8 = 0 := by cases s.layout <;> decide
        simp [storeArea, frameArea, stack]
        omega
      · cases ok
    · simp [store, guard, ready, stack] at ok
      split at ok
      · split at ok
        · simp [storeArea, totalsArea, stack]
          omega
        · cases ok
      · cases ok
  · simp [store, guard, ready] at ok
    cases ok

/-- A concrete store writes the low byte at the lowest address. -/
def write64 (m : Memory) (dst x : Word) : Memory :=
  fun p => if dst.toNat ≤ p.toNat ∧ p.toNat < dst.toNat + 8 then
             some (lane x (p.toNat - dst.toNat))
           else m p

theorem readBack (m : Memory) (dst x : Word) (fits : dst.toNat + 8 ≤ 2^64) :
    read64 (write64 m dst x) dst = some x := by
  apply littleEndian
  intro i hi
  have addr : (offset dst i).toNat = dst.toNat + i := by
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [write64, addr, if_pos (by omega), Nat.add_sub_cancel_left]

/-- An accepted store in either ABI layout preserves all input columns.
Each component of a pair transfer goes through this same store check.
The byte payload is arbitrary, so the result covers opaque saved values. -/
theorem afterStore (backing : Backing m base n rows)
    {s t : CPU} {reg off : Nat} {v : Cell} {tp sp : Word}
    (sep : Separation base n s.layout tp sp) (ok : store s reg off v = some t)
    (x : Word) :
    let dst := offset (storeArea s reg tp sp).base off
    dst.toNat + 8 ≤ 2^64 ∧ read64 (write64 m dst x) dst = some x ∧
    Backing (write64 m dst x) base n rows := by
  let area := storeArea s reg tp sp
  have fits : area.stop ≤ 2^64 := by
    unfold area storeArea
    split
    · rw [frameExact sep.frameFit]
      exact Nat.le_of_lt sp.isLt
    · exact sep.totalsFit
  have bound : off + 8 ≤ area.size := storeBound tp sp ok
  let dst := offset area.base off
  have addr : dst.toNat = area.base.toNat + off := by
    unfold Region.stop at fits
    unfold dst
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have stop : dst.toNat + 8 ≤ area.stop := by unfold Region.stop; omega
  have exactEnd := Nat.le_trans stop fits
  refine ⟨exactEnd, readBack m dst x exactEnd, afterWrites backing ⟨sep, ?_⟩⟩
  intro p changed
  have inside : area.contains p := by
    change write64 m dst x p ≠ m p at changed
    unfold write64 at changed
    split at changed
    · unfold Region.contains
      omega
    · contradiction
  unfold area storeArea at inside
  split at inside
  · exact .inr inside
  · exact .inl inside

-- The row below begins at index three in each backing vector. Every
-- column has its own base, and each byte of a word has a different value.
private def fixture (c : Nat) : Word := BitVec.ofNat 64 (0x1000 + 0x110 * c)
private def pattern : Memory := fun p => some (p.extractLsb' 0 8)

example : readRow pattern fixture 1 2 =
    some ⟨3, 0x2f2e2d2c2b2a2928, 0x3f3e3d3c3b3a3938,
          0x4f4e4d4c4b4a4948, 0x5f5e5d5c5b5a5958, 0x6f6e6d6c6b6a6968,
          0x7f7e7d7c7b7a7978, 0x73⟩ := by rfl

example : readRow (fun p => if p == 0x167f then none else pattern p) fixture 1 2 =
    none := by rfl
example : readCell pattern fixture 1 2 false 0 = none := by rfl
example : readCell pattern fixture 1 2 true 1 = none := by rfl
example : readCell pattern fixture 1 2 true 8 = none := by rfl

#print axioms selectedRow
#print axioms indexedTransfer
#print axioms afterWrites
#print axioms afterStore
end NiuePay.A64.ColumnMemory
