import DeferredCPU
import DeferredLoop

/-!
Column bytes at the incoming Darwin ARM64 call. Registers x1 through x7
address pairs (data, length). The pointer to the eighth pair is the
word at incoming SP. The descriptors contain data addresses adjusted
to the selected start. Each indexed load adds the live index separately.
An unavailable byte gives a failed read.

The layout at entry, allocation sizes and byte contents are hypotheses.
The caller must keep the input areas separate from the 96-byte totals
and the 144-byte private frame. Each indexed read can use a fresh memory
snapshot with arbitrary changes confined to these two mutable areas.
-/
namespace NiuePay.A64.Deferred.Bytes
open NiuePay.Batch
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Byte := BitVec 8
abbrev Memory := Word → Option Byte

structure Call where
  sp : Word
  x : Nat → Word

structure Slice where
  base : Nat → Word
  rows : List Row
  lo : Word
  count : Word

def Slice.selected (v : Slice) : List Row :=
  (v.rows.drop v.lo.toNat).take v.count.toNat

def lengths (w : Word) : Lengths := ⟨w, w, w, w, w, w, w, w⟩

def lane (v : Word) (i : Nat) : Byte := v.extractLsb' (8 * i) 8

def offset (p : Word) (k : Nat) : Word := p + BitVec.ofNat 64 k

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

theorem littleEndian {m : Memory} {p v : Word}
    (bytes : ∀ i, i < 8 → m (offset p i) = some (lane v i)) :
    read64 m p = some v := by
  unfold read64
  rw [bytes 0 (by decide), bytes 1 (by decide), bytes 2 (by decide),
      bytes 3 (by decide), bytes 4 (by decide), bytes 5 (by decide),
      bytes 6 (by decide), bytes 7 (by decide)]
  change some (lane v 7 ++ lane v 6 ++ lane v 5 ++ lane v 4 ++ lane v 3 ++
               lane v 2 ++ lane v 1 ++ lane v 0) = some v
  unfold lane
  repeat' (rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'] <;> try rfl)
  exact congrArg some BitVec.extractLsb'_eq_self

theorem offsetExact {p : Word} {k : Nat} (fits : p.toNat + k < 2^64) :
    (offset p k).toNat = p.toNat + k := by
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt fits]

/-- Mathematical placement of an initialized 64-bit field. -/
def Stored (m : Memory) (addr : Nat) (value : Word) : Prop :=
  ∀ i, i < 8 → m (BitVec.ofNat 64 (addr + i)) = some (lane value i)

theorem Stored.read {m : Memory} {p w : Word} {addr : Nat}
    (bytes : Stored m addr w) (pos : p.toNat = addr) (bound : addr + 8 ≤ 2^64) :
    read64 m p = some w := by
  apply littleEndian
  intro i hi
  have exactAddr : (offset p i).toNat = addr + i :=
    (offsetExact (by omega)).trans (by rw [pos])
  rw [← bytes i hi, ← exactAddr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def narrow (c : Nat) : Bool := c == 0 || c == 7

def width (c : Nat) : Nat := if narrow c then 1 else 8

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

def address (p idx : Word) (c : Nat) : Word :=
  if narrow c then p + idx else p + (idx <<< 3)

private theorem addressExact {p idx : Word} {c : Nat}
    (fits : p.toNat + idx.toNat * width c < 2^64) :
    (address p idx c).toNat = p.toNat + idx.toNat * width c := by
  unfold address
  split <;> rename_i h
  · simp only [width, if_pos h, Nat.mul_one] at fits ⊢
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  · simp only [width, if_neg h] at fits ⊢
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (p.toNat + idx.toNat * 8 % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : idx.toNat * 8 < 2^64), Nat.mod_eq_of_lt fits]

def Slice.adjusted (v : Slice) (c : Nat) := address (v.base c) v.lo c
def slot (c : Nat) := 16 * (c + 1)
def descriptorAddr (x : Call) (c : Nat) := offset x.sp (slot c)

/-- Two disjoint half-open intervals, in mathematical byte coordinates. -/
def Apart (a len b size : Nat) := a + len ≤ b ∨ b + size ≤ a

def Protected (x : Call) (addr size : Nat) :=
  Apart addr size (x.x 0).toNat 96 ∧ Apart addr size (x.sp.toNat - 144) 144

structure View (m : Memory) (x : Call) (v : Slice) : Prop where
  stack : 144 ≤ x.sp.toNat ∧ x.sp.toNat + 160 ≤ 2^64 ∧ x.sp.toNat % 16 = 0
  record : (x.x 0).toNat + 96 ≤ 2^64 ∧ (x.x 0).toNat % 8 = 0
  separate : Apart (x.x 0).toNat 96 (x.sp.toNat - 144) (144 + 160)
  range : v.lo.toNat + v.count.toNat ≤ v.rows.length
  registers : ∀ c, c < 7 → x.x (c+1) = descriptorAddr x c
  flags : Stored m x.sp.toNat (descriptorAddr x 7)
  pointers : ∀ c, c < 8 → Stored m (x.sp.toNat + slot c) (v.adjusted c)
  counts : ∀ c, c < 8 → Stored m (x.sp.toNat + slot c + 8) v.count
  fits : ∀ c, c < 8 → (v.base c).toNat + v.rows.length * width c < 2^64
  aligned : ∀ c, c < 8 → (v.base c).toNat % width c = 0
  isolated : ∀ c, c < 8 → Protected x (v.base c).toNat (v.rows.length * width c)
  initialized : ∀ k r, v.rows[k]? = some r → ∀ c, c < 8 → ∀ i, i < width c →
    m (BitVec.ofNat 64 ((v.base c).toNat + k * width c + i)) = some (rowByte r c i)

def Writes (m now : Memory) (x : Call) : Prop :=
  ∀ p, now p ≠ m p →
    ((x.x 0).toNat ≤ p.toNat ∧ p.toNat < (x.x 0).toNat + 96) ∨
    (x.sp.toNat - 144 ≤ p.toNat ∧ p.toNat < x.sp.toNat)

variable {m now : Memory} {x : Call} {v : Slice} {c : Nat} {j : Word} {r : Row}

private theorem preserved {addr size k : Nat} (writes : Writes m now x)
    (protect : Protected x addr size) (bound : addr + size ≤ 2^64)
    (inside : addr ≤ k ∧ k < addr + size) :
    now (BitVec.ofNat 64 k) = m (BitVec.ofNat 64 k) := by
  apply Classical.byContradiction
  intro diff
  have changed := writes _ diff
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)] at changed
  unfold Protected Apart at protect
  omega

theorem afterWrites (view : View m x v) (writes : Writes m now x) :
    View now x v := by
  obtain ⟨room, bound, _⟩ := view.stack
  have split := view.separate
  have protect : Protected x x.sp.toNat 160 := by unfold Protected Apart at *; omega
  have stable : ∀ k, x.sp.toNat ≤ k → k < x.sp.toNat + 160 →
      now (BitVec.ofNat 64 k) = m (BitVec.ofNat 64 k) :=
    fun _ lower upper => preserved writes protect bound ⟨lower, upper⟩
  refine {view with flags := ?_, pointers := ?_, counts := ?_, initialized := ?_}
  · intro i hi
    rw [stable _ (by omega) (by omega)]
    exact view.flags i hi
  · intro col hc i hi
    unfold slot
    rw [stable _ (by omega) (by omega)]
    exact view.pointers col hc i hi
  · intro col hc i hi
    unfold slot
    rw [stable _ (by omega) (by omega)]
    exact view.counts col hc i hi
  · intro k row found col hc i hi
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp found
    have last := Nat.mul_le_mul_right (width col) (show k+1 ≤ v.rows.length from hk)
    rw [Nat.succ_mul] at last
    rw [preserved writes (view.isolated col hc) (Nat.le_of_lt (view.fits col hc)) (by omega)]
    exact view.initialized k row found col hc i hi

/-- The eighth pointer is read from the first word above the private frame. -/
def argument (m : Memory) (x : Call) (c : Nat) : Option Word :=
  if c < 7 then some (x.x (c+1))
  else if c = 7 then read64 m x.sp
  else none

def descriptor (m : Memory) (x : Call) (c : Nat) : Option (Word × Word) := do
  let p ← argument m x c
  return (← read64 m p, ← read64 m (offset p 8))

private def countAt (m : Memory) (x : Call) (c : Nat) : Option Word := do
  let p ← argument m x c
  read64 m (offset p 8)

private def pointerAt (m : Memory) (x : Call) (c : Nat) : Option Word := do
  read64 m (← argument m x c)

private theorem descriptorParts (view : View m x v) (hc : c < 8) :
    descriptor m x c = some (v.adjusted c, v.count) ∧
    countAt m x c = some v.count ∧ pointerAt m x c = some (v.adjusted c) := by
  have bound := view.stack.2.1
  have lim : slot c + 16 ≤ 160 := by unfold slot; omega
  have ptr : argument m x c = some (descriptorAddr x c) := by
    unfold argument
    by_cases h : c < 7
    · rw [if_pos h, view.registers c h]
    · have eq : c = 7 := by omega
      rw [if_neg h, if_pos eq, eq]
      exact view.flags.read rfl (by omega)
  have p : (descriptorAddr x c).toNat = x.sp.toNat + slot c := offsetExact (by omega)
  have q : (offset (descriptorAddr x c) 8).toNat = x.sp.toNat + slot c + 8 :=
    (offsetExact (by omega)).trans (by rw [p])
  have data := (view.pointers c hc).read p (by omega)
  have len := (view.counts c hc).read q (by omega)
  simp [descriptor, ptr, data, len, countAt, pointerAt]

theorem descriptorEq (view : View m x v) (hc : c < 8) :
    descriptor m x c = some (v.adjusted c, v.count) := (descriptorParts view hc).1

theorem adjustedExact (view : View m x v) (hc : c < 8) :
    (v.adjusted c).toNat = (v.base c).toNat + v.lo.toNat * width c := by
  have hi := view.range
  have fits := view.fits c hc
  have le := Nat.mul_le_mul_right (width c) (show v.lo.toNat ≤ v.rows.length by omega)
  exact addressExact (by omega)

/-- At all eight widths, each lane is aligned relative to the selected
element, lies inside the original allocation and has its exact integer
address. This covers both the slice adjustment and the indexed load. -/
theorem located (view : View m x v) (lt : j.toNat < v.count.toNat) (hc : c < 8) :
    let p := address (v.adjusted c) j c
    p.toNat % width c = 0 ∧
    ∀ i, i < width c →
      (offset p i).toNat = (v.base c).toNat + (v.lo.toNat + j.toNat) * width c + i ∧
      (v.base c).toNat ≤ (offset p i).toNat ∧
      (offset p i).toNat < (v.base c).toNat + v.rows.length * width c := by
  have hi := view.range
  have fits := view.fits c hc
  have first := adjustedExact view hc
  have last := Nat.mul_le_mul_right (width c)
    (show v.lo.toNat + j.toNat + 1 ≤ v.rows.length by omega)
  rw [Nat.succ_mul] at last
  have sum := Nat.add_mul v.lo.toNat j.toNat (width c)
  have pos := addressExact (p := v.adjusted c) (idx := j) (c := c) (by omega)
  rw [first, Nat.add_assoc, ← sum] at pos
  dsimp only
  constructor
  · rw [pos, Nat.add_mod, view.aligned c hc, Nat.mul_mod_left, Nat.zero_add, Nat.zero_mod]
  · intro i hi'
    rw [offsetExact (by omega), pos]
    omega

def readCell (m : Memory) (x : Call) (j : Word) (byte : Bool) (c : Nat) : Option Value := do
  let (base, n) ← descriptor m x c
  if j.toNat < n.toNat ∧ byte = narrow c then
    let p := address base j c
    if byte then return .small (← m p).toNat
    else return .word (← read64 m p)
  else none

private theorem bytesAt (view : View m x v) (lt : j.toNat < v.count.toNat)
    (row : v.rows[v.lo.toNat + j.toNat]? = some r) (col : Nat) (hc : col < 8)
    (i : Nat) (hi : i < width col) :
    m (offset (address (v.adjusted col) j col) i) = some (rowByte r col i) := by
  have eq := ((located view lt hc).2 i hi).1
  rw [← view.initialized _ _ row col hc i hi, ← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Both wrong widths and unsupported columns fail in the byte reader
and the tagged executor. No typed element is supplied by the caller. -/
theorem cellEq (view : View m x v) (lt : j.toNat < v.count.toNat)
    (row : v.rows[v.lo.toNat + j.toNat]? = some r) (byte : Bool) (col : Nat) :
    readCell m x j byte col = cell r byte col := by
  let p := fun k => address (v.adjusted k) j k
  have bytes := bytesAt view lt row
  have k : m (p 0) = some r.k := by
    simpa [offset, p, rowByte] using bytes 0 (by decide) 0 (by decide)
  have s : read64 m (p 1) = some r.s := littleEndian (bytes 1 (by decide))
  have c' : read64 m (p 2) = some r.c := littleEndian (bytes 2 (by decide))
  have w : read64 m (p 3) = some r.w := littleEndian (bytes 3 (by decide))
  have n : read64 m (p 4) = some r.n := littleEndian (bytes 4 (by decide))
  have ac : read64 m (p 5) = some r.ac := littleEndian (bytes 5 (by decide))
  have af : read64 m (p 6) = some r.af := littleEndian (bytes 6 (by decide))
  have f : m (p 7) = some r.f := by
    simpa [offset, p, rowByte] using bytes 7 (by decide) 0 (by decide)
  by_cases supported : col < 8
  · unfold readCell
    rw [descriptorEq view supported]
    have cases8 : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 ∨ col = 4 ∨ col = 5 ∨
        col = 6 ∨ col = 7 := by omega
    dsimp only [p] at k s c' w n ac af f
    rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases byte <;> simp [lt, narrow, k, s, c', w, n, ac, af, f, cell]
  · have above : col = col - 8 + 8 := by omega
    rw [above]
    cases byte <;> simp [readCell, descriptor, argument, cell,
      show ¬col - 8 + 8 < 7 by omega, show col - 8 + 8 ≠ 7 by omega]

/-- The load consumes the register holding this index and the register
holding this column. The byte result is installed at its destination. -/
theorem indexedTransfer (view : View m x v) (lt : j.toNat < v.count.toNat)
    (row : v.rows[v.lo.toNat + j.toNat]? = some r) (state : CPU)
    (byte : Bool) (dst base idx : Nat)
    (data : state.x base = .data c) (index : state.x idx = .index j) :
    transfer (lengths v.count) (some r) state (.indexed byte dst base idx) =
      (readCell m x j byte c).map (fun value =>
        {state with x := fun a => if a == dst then value else state.x a}) := by
  rw [cellEq view lt row]
  simp only [transfer, data, index, Option.bind_eq_bind, Option.bind_some]
  cases cell r byte c <;> rfl

private def assemble (get : Bool → Nat → Option Value) : Option Row := do
  let .small k ← get true 0 | none
  let .word s ← get false 1 | none
  let .word c ← get false 2 | none
  let .word w ← get false 3 | none
  let .word n ← get false 4 | none
  let .word ac ← get false 5 | none
  let .word af ← get false 6 | none
  let .small f ← get true 7 | none
  return ⟨BitVec.ofNat 8 k, s, c, w, n, ac, af, BitVec.ofNat 8 f⟩

def fetch (m : Memory) (x : Call) (i : Nat) : Option Row :=
  if i < 2^64 then assemble (readCell m x (BitVec.ofNat 64 i)) else none

theorem selectedRow (view : View m x v) (i : Nat) (lt : i < v.count.toNat) :
    fetch m x i = v.selected[i]? := by
  have bound : i < 2^64 := Nat.lt_trans lt v.count.isLt
  have index : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have range := view.range
  have valid : v.lo.toNat + i < v.rows.length := by omega
  let row := v.rows[v.lo.toNat + i]
  have source : v.rows[v.lo.toNat + i]? = some row := List.getElem?_eq_getElem valid
  have all : readCell m x (BitVec.ofNat 64 i) = cell row := by
    funext byte col
    apply cellEq view (by rwa [index])
    rwa [index]
  rw [Slice.selected, List.getElem?_take_of_lt lt, List.getElem?_drop, source,
      fetch, if_pos bound, all]
  simp [assemble, cell]

/-- The shape check reads the lengths before consulting any element. -/
def readLengths (m : Memory) (x : Call) : Option Lengths := do
  return ⟨← countAt m x 0, ← countAt m x 1, ← countAt m x 2, ← countAt m x 3,
          ← countAt m x 4, ← countAt m x 5, ← countAt m x 6, ← countAt m x 7⟩

theorem lengthsEq (view : View m x v) :
    readLengths m x = some (lengths v.count) := by
  have len : ∀ c, c < 8 → countAt m x c = some v.count :=
    fun _ hc => (descriptorParts view hc).2.1
  simp [readLengths, lengths, len 0 (by decide), len 1 (by decide),
    len 2 (by decide), len 3 (by decide), len 4 (by decide), len 5 (by decide),
    len 6 (by decide), len 7 (by decide)]

/-- PCs 35–43 load all eight data pointers even for a zero count. -/
def readPointers (m : Memory) (x : Call) : Option (List Word) := do
  return [← pointerAt m x 0, ← pointerAt m x 1, ← pointerAt m x 2, ← pointerAt m x 3,
          ← pointerAt m x 4, ← pointerAt m x 5, ← pointerAt m x 6, ← pointerAt m x 7]

theorem pointersEq (view : View m x v) :
    readPointers m x = some ([0,1,2,3,4,5,6,7].map v.adjusted) := by
  have ptr : ∀ c, c < 8 → pointerAt m x c = some (v.adjusted c) :=
    fun _ hc => (descriptorParts view hc).2.2
  simp [readPointers, ptr 0 (by decide), ptr 1 (by decide),
    ptr 2 (by decide), ptr 3 (by decide), ptr 4 (by decide), ptr 5 (by decide),
    ptr 6 (by decide), ptr 7 (by decide)]

/-- Placement of the twelve opening fields at the offsets used by the CPU. -/
def Opening (m : Memory) (x : Call) (s : Totals) :=
  ∀ o w, field s o = .word w → Stored m ((x.x 0).toNat + o) w

def readOpening (m : Memory) (x : Call) : Option Totals := do
  let get := fun o => read64 m (offset (x.x 0) o)
  return ⟨← get 0, ← get 8, ← get 16, ← get 24, ← get 32, ← get 40,
          ← get 48, ← get 56, ← get 64, ← get 72, ← get 80, ← get 88⟩

theorem openingEq {s : Totals} (view : View m x v) (h : Opening m x s) :
    readOpening m x = some s := by
  have fits := view.record.1
  have hw : ∀ o w, field s o = .word w → o + 8 ≤ 96 →
      read64 m (offset (x.x 0) o) = some w := by
    intro o w isField valid
    exact (h o w isField).read (offsetExact (by omega)) (by omega)
  simp [readOpening, hw 0 s.m rfl (by decide), hw 8 s.sh rfl (by decide),
    hw 16 s.sl rfl (by decide), hw 24 s.ch rfl (by decide), hw 32 s.cl rfl (by decide),
    hw 40 s.wh rfl (by decide), hw 48 s.wl rfl (by decide), hw 56 s.p rfl (by decide),
    hw 64 s.qh rfl (by decide), hw 72 s.ql rfl (by decide),
    hw 80 s.ph rfl (by decide), hw 88 s.pl rfl (by decide)]

theorem size (view : View m x v) : v.selected.length = (lengths v.count).kind.toNat := by
  have hi := view.range
  change _ = v.count.toNat
  rw [Slice.selected, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

variable (entry : Entry) (fast : Fast) (slow : Slow)
  (hEntry : ∀ n s, entry n s = some (entrySpec n s))
  (hFast : ∀ (n : Lengths) s d i r, i < n.kind → fast n s d i r = some (fastSpec n s d i r))
  (hSlow : ∀ (n : Lengths) d i r, i < n.kind → slow n d i r = some (slowSpec n d i r))

/-- Every valid shape requires the pointers and opening bytes, even
an empty batch. On shape rejection s denotes the untouched totals. -/
def run (m : Memory) (x : Call) (s : Totals) (snap : Nat → Memory) :
    Option (Outcome Totals) := do
  let n ← readLengths m x
  let initial ← if n.valid then do
      let _ ← readPointers m x
      readOpening m x
    else some s
  walk fast slow n initial (fun j => fetch (snap j) x j) n.kind.toNat (entry n initial)

include hEntry in
theorem malformed {n : Lengths} (header : readLengths m x = some n) (bad : ¬n.valid)
    (s : Totals) (snap : Nat → Memory) :
    run entry fast slow m x s snap = some ⟨s, 0, 7⟩ := by
  simp [run, header, bad, hEntry, entrySpec, walk]

include hEntry in
theorem empty {n : Lengths} (header : readLengths m x = some n) (good : n.valid)
    (zero : n.kind = 0) (s : Totals) {ptrs : List Word} (ptr : readPointers m x = some ptrs)
    (initial : readOpening m x = some s) (snap : Nat → Memory) :
    run entry fast slow m x s snap = some ⟨s, 0, 0⟩ := by
  simp [run, header, good, zero, ptr, initial, hEntry, entrySpec, walk]

include hEntry hFast hSlow in
theorem agreement (view : View m x v) (s : Totals) (initial : Opening m x s)
    (snap : Nat → Memory) (writes : ∀ j, j < v.count.toNat → Writes m (snap j) x) :
    run entry fast slow m x s snap = DeltaTotal.run (lengths v.count) s v.selected := by
  simp [run, lengthsEq view, pointersEq view, openingEq view initial]
  apply agreementRead entry fast slow hEntry hFast hSlow _ _ _ (fun _ => size view)
  exact fun j lt => selectedRow (afterWrites view (writes j lt)) j lt

include hEntry hFast hSlow in
theorem batch (view : View m x v) (s : Totals) (initial : Opening m x s)
    (snap : Nat → Memory) (writes : ∀ j, j < v.count.toNat → Writes m (snap j) x) :
    ∃ out, run entry fast slow m x s snap = some out ∧
      BatchPost (lengths v.count) s v.selected out ∧
      (roomLoop step (lengths v.count) s v.selected).returns .entry out := by
  rw [agreement entry fast slow hEntry hFast hSlow view s initial snap writes]
  exact DeltaTotal.batch _ _ _ (fun _ => size view)

#print axioms littleEndian
#print axioms afterWrites
#print axioms descriptorEq
#print axioms adjustedExact
#print axioms located
#print axioms cellEq
#print axioms indexedTransfer
#print axioms selectedRow
#print axioms lengthsEq
#print axioms pointersEq
#print axioms openingEq
#print axioms size
#print axioms malformed
#print axioms empty
#print axioms agreement
#print axioms batch
end NiuePay.A64.Deferred.Bytes
