import ByteBatch

/-!
The successful Darwin ARM64 adapter path from word 34 to the instruction
before BL. The checked guard has left the Columns address in x8, the
lower index in x2 and the selected length in x9. The Rust Vec storage
layout, the incoming register values, initialized disjoint ranges and
the meaning of this ARM64 subset are assumptions.

The adapter copies adjusted pointers, including the one-past address
on an empty suffix. Its 160-byte frame also contains the caller's FP
and LR. The callee receives seven descriptors in x1 to x7 and reads
the eighth descriptor address from the word at its incoming SP.
-/
namespace NiuePay.A64.DescriptorMemory
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def adapterWords : List Nat := [
  0xd10283ff, 0xa9097bfd, 0x910243fd, 0xf940050a, 0x8b02014a,
  0xf940110b, 0xd37df04c, 0x8b0c016b, 0xf9401d0d, 0x8b0c01ad,
  0xf940290e, 0x8b0c01ce, 0xf940350f, 0x8b0c01ef, 0xf9404110,
  0x8b0c0210, 0xf9405911, 0xf9404d08, 0x8b0c0108, 0x8b02022c,
  0xa90127ea, 0xa90227eb, 0xa90327ed, 0xa90427ee, 0xa93c27af,
  0xa93d27b0, 0xa93e27a8, 0xa93f27ac, 0xd10043a8, 0xf90003e8,
  0x910043e1, 0x910083e2, 0x9100c3e3, 0x910103e4, 0xd10103a5,
  0xd100c3a6, 0xd10083a7]

structure Arguments where
  mem : Memory
  sp : Word
  fp : Word
  totals : Word
  x1 : Word
  x2 : Word
  x3 : Word
  x4 : Word
  x5 : Word
  x6 : Word
  x7 : Word

abbrev Regs := Nat → Word

private def put (x : Regs) (k : Nat) (v : Word) : Regs :=
  fun r => if r == k then v else x r

private def back (p : Word) (i : Nat) := p - BitVec.ofNat 64 i

private def pair (m : Memory) (p x y : Word) : Memory :=
  write64 (write64 m p x) (offset p 8) y

/-- The retained block uses only 64-bit operations. Register 31 is SP in
address and immediate operations. Instructions which would require an
XZR operand instead are excluded here. STP uses signed scaled offsets. -/
def execute : List Nat → Regs → Memory → Option Arguments
  | [], x, m => some ⟨m, x 31, x 29, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩
  | w :: tail, x, m =>
    let d := w % 32
    let a := w / 32 % 32
    let imm := w / 1024 % 4096
    let next := fun y => execute tail y m
    if w / 0x400000 == 0x91000000 / 0x400000 then next (put x d (offset (x a) imm))
    else if w / 0x400000 == 0xd1000000 / 0x400000 then next (put x d (back (x a) imm))
    else if w / 0x400000 == 0xf9400000 / 0x400000 && d != 31 then do
      let v ← read64 m (offset (x a) (imm * 8))
      next (put x d v)
    else if w / 0x400000 == 0xf9000000 / 0x400000 && d != 31 then
      execute tail x (write64 m (offset (x a) (imm * 8)) (x d))
    else if w / 0x400000 == 0xa9000000 / 0x400000 && d != 31 && w / 1024 % 32 != 31 then
      let off := w / 32768 % 128
      let p := if off < 64 then offset (x a) (8 * off) else back (x a) (8 * (128 - off))
      execute tail x (pair m p (x d) (x (w / 1024 % 32)))
    else if w == 0xd37df04c then next (put x 12 (x 2 <<< 3))
    else
      let b := w / 65536 % 32
      if w == 0x8b000000 + 65536 * b + 32 * a + d && d != 31 && a != 31 && b != 31 then
        next (put x d (x a + x b))
      else none

def stack (x : Regs) := back (x 31) 160

def saved (x : Regs) (m : Memory) :=
  pair m (offset (stack x) 144) (x 29) (x 30)

private def stores (x : Regs) (m : Memory) (b : Bases) : Arguments :=
  let sp := stack x
  let fp := offset sp 144
  let data := fun c => address (b c) (x 2) (ColumnMemory.wide c)
  let m := pair m (offset sp 16) (data 0) (x 9)
  let m := pair m (offset sp 32) (data 1) (x 9)
  let m := pair m (offset sp 48) (data 2) (x 9)
  let m := pair m (offset sp 64) (data 3) (x 9)
  let m := pair m (back fp 64) (data 4) (x 9)
  let m := pair m (back fp 48) (data 5) (x 9)
  let m := pair m (back fp 32) (data 6) (x 9)
  let m := pair m (back fp 16) (data 7) (x 9)
  let m := write64 m (offset sp 0) (back fp 16)
  ⟨m, sp, fp, x 0, offset sp 16, offset sp 32, offset sp 48, offset sp 64,
    back fp 64, back fp 48, back fp 32⟩

/-- The final data loads use x17 for flags before x8 is overwritten.
Reading them in the other order would lose the vector base. -/
private def lifted (x : Regs) (m : Memory) : Option Arguments := do
  let mem := saved x m
  let b0 ← read64 mem (offset (x 8) 8)
  let b1 ← read64 mem (offset (x 8) 32)
  let b2 ← read64 mem (offset (x 8) 56)
  let b3 ← read64 mem (offset (x 8) 80)
  let b4 ← read64 mem (offset (x 8) 104)
  let b5 ← read64 mem (offset (x 8) 128)
  let b7 ← read64 mem (offset (x 8) 176)
  let b6 ← read64 mem (offset (x 8) 152)
  return stores x mem (fun c => match c with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7)

private theorem reduction (x : Regs) (m : Memory) :
    execute adapterWords x m = lifted x m := by rfl

def area (x : Regs) : Region := ⟨stack x, 160⟩
def vectors (x : Regs) : Region := ⟨x 8, 192⟩

structure Frame (x : Regs) : Prop where
  room : 160 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0

structure Columns (x : Regs) (m : Memory) (b : Bases) (n : Lengths) : Prop where
  fit : (vectors x).stop ≤ 2^64
  aligned : (x 8).toNat % 8 = 0
  separate : (vectors x).separate (area x)
  data : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset (x 8) (24*c + 8 + i)) = some (lane (b c) i)
  lengths : ∀ c v, lengthAt n c = some v → ∀ i, i < 8 →
    m (offset (x 8) (24*c + 16 + i)) = some (lane v i)

variable {x : Regs} {m : Memory} {b : Bases} {n : Lengths}
  {c i k : Nat} {hi j : Word} {rows : List Row}

theorem Frame.fit (f : Frame x) : (area x).stop = (x 31).toNat := by
  have bound := f.room
  have ge : (160 : Word) ≤ x 31 := BitVec.le_def.mpr bound
  change ((x 31) - 160).toNat + 160 = _
  rw [BitVec.toNat_sub_of_le ge]
  exact Nat.sub_add_cancel bound

theorem Frame.position (f : Frame x) (lt : k < 160) :
    (offset (stack x) k).toNat = (stack x).toNat + k := by
  have cap : (stack x).toNat + 160 < 2^64 := by
    change (area x).stop < 2^64
    rw [f.fit]
    exact (x 31).isLt
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]

private theorem next (p : Word) (a b : Nat) :
    offset (offset p a) b = offset p (a + b) := by
  simp [offset, BitVec.add_assoc, BitVec.ofNat_add]

private theorem previous (p : Word) {a b : Nat} (h : b ≤ a) :
    back (offset p a) b = offset p (a - b) := by
  conv => lhs; rw [← Nat.sub_add_cancel h, ← next]
  simp [offset, back, BitVec.add_sub_cancel]

def readLengths (x : Regs) (m : Memory) : Option Lengths := do
  let len := fun c => read64 m (offset (x 8) (24*c + 16))
  return ⟨← len 0, ← len 1, ← len 2, ← len 3, ← len 4, ← len 5, ← len 6, ← len 7⟩

theorem Columns.read (v : Columns x m b n) : readLengths x m = some n := by
  have eq : ∀ c y, lengthAt n c = some y →
      read64 m (offset (x 8) (24*c + 16)) = some y := by
    intro col y found
    apply ColumnMemory.littleEndian
    intro i lt
    rw [next, v.lengths col y found i lt]
  unfold readLengths
  dsimp only
  rw [eq 0 n.kind rfl, eq 1 n.scheduled rfl, eq 2 n.collected rfl, eq 3 n.waived rfl,
    eq 4 n.count rfl, eq 5 n.assessedCount rfl, eq 6 n.assessedFee rfl, eq 7 n.flags rfl]
  rfl

private theorem savedOutside (f : Frame x) {q : Word} (outside : ¬(area x).contains q) :
    saved x m q = m q := by
  change ¬((stack x).toNat ≤ q.toNat ∧ q.toNat < (stack x).toNat + 160) at outside
  unfold saved pair write64
  rw [next, f.position (by decide : 144 + 8 < 160), f.position (by decide : 144 < 160)]
  split
  · omega
  split
  · omega
  rfl

private theorem dataRead (f : Frame x) (v : Columns x m b n) (c : Nat) (hc : c < 8) :
    read64 (saved x m) (offset (x 8) (24*c + 8)) = some (b c) := by
  apply ColumnMemory.littleEndian
  intro i lt
  rw [next]
  have fit : (x 8).toNat + 192 ≤ 2^64 := v.fit
  have exactPos : (offset (x 8) (24*c + 8 + i)).toNat = (x 8).toNat + (24*c + 8 + i) := by
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24*c + 8 + i < 2^64), Nat.mod_eq_of_lt (by omega)]
  have outside : ¬(area x).contains (offset (x 8) (24*c + 8 + i)) := by
    have sep : (x 8).toNat + 192 ≤ (area x).base.toNat ∨ (area x).stop ≤ (x 8).toNat := v.separate
    rw [Region.contains]
    omega
  rw [savedOutside f outside, v.data c hc i lt]

def slot (c : Nat) := 16 * (c+1)
def ptr (x : Regs) (c : Nat) := offset (stack x) (slot c)
def adjusted (x : Regs) (b : Bases) (c : Nat) := address (b c) (x 2) (ColumnMemory.wide c)

private def positions : List Nat :=
  [16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,0]

private def payload (x : Regs) (b : Bases) (k : Nat) : Word :=
  if k == 0 then ptr x 7 else if k % 16 == 0 then adjusted x b (k/16 - 1) else x 9

private def copy (x : Regs) (m : Memory) (b : Bases) (keys : List Nat) :=
  keys.foldl (fun mem k => write64 mem (offset (stack x) k) (payload x b k)) m

def delivered (x : Regs) (m : Memory) (b : Bases) : Arguments :=
  ⟨copy x (saved x m) b positions, stack x, offset (stack x) 144, x 0,
    ptr x 0, ptr x 1, ptr x 2, ptr x 3, ptr x 4, ptr x 5, ptr x 6⟩

private theorem normalized (x : Regs) (m : Memory) (b : Bases) :
    stores x (saved x m) b = delivered x m b := by
  simp only [stores, pair, previous (a := 144) (b := 64) _ (by decide),
             previous (a := 144) (b := 48) _ (by decide),
             previous (a := 144) (b := 32) _ (by decide),
             previous (a := 144) (b := 16) _ (by decide), next]
  rfl

/-- Interpret the 37 words, including the ordered saves, all eight vector
base loads, eight paired stores, the stacked argument and x1 through x7. -/
theorem prepare (f : Frame x) (v : Columns x m b n) :
    execute adapterWords x m = some (delivered x m b) := by
  rw [reduction]
  unfold lifted
  dsimp only
  have data := dataRead f v
  rw [show read64 (saved x m) (offset (x 8) 8) = some (b 0) from data 0 (by decide),
      show read64 (saved x m) (offset (x 8) 32) = some (b 1) from data 1 (by decide),
      show read64 (saved x m) (offset (x 8) 56) = some (b 2) from data 2 (by decide),
      show read64 (saved x m) (offset (x 8) 80) = some (b 3) from data 3 (by decide),
      show read64 (saved x m) (offset (x 8) 104) = some (b 4) from data 4 (by decide),
      show read64 (saved x m) (offset (x 8) 128) = some (b 5) from data 5 (by decide),
      show read64 (saved x m) (offset (x 8) 176) = some (b 7) from data 7 (by decide),
      show read64 (saved x m) (offset (x 8) 152) = some (b 6) from data 6 (by decide),
      ← normalized]
  rfl

private theorem unchanged {m' : Memory} (p : Word)
    (eq : ∀ i, i < 8 → m' (offset p i) = m (offset p i)) :
    read64 m' p = read64 m p := by
  unfold read64
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]

private theorem inside {k : Nat} (hk : k ∈ positions) : k < 144 ∧ k % 8 = 0 := by
  simp only [positions, List.mem_cons, List.not_mem_nil, or_false] at hk
  omega

private theorem wordAt (f : Frame x) (hk : k ∈ positions) (m : Memory) (b : Bases)
    {keys : List Nat} (subset : ∀ j ∈ keys, j ∈ positions) :
    read64 (copy x m b keys) (offset (stack x) k) =
      if k ∈ keys then some (payload x b k) else read64 m (offset (stack x) k) := by
  obtain ⟨lim, aligned⟩ := inside hk
  have cap := f.fit
  change (stack x).toNat + 160 = (x 31).toNat at cap
  induction keys generalizing m with
  | nil => simp [copy]
  | cons a tail ih =>
    have ha := inside (subset a List.mem_cons_self)
    have rest : ∀ j ∈ tail, j ∈ positions := fun j hj => subset j (List.mem_cons_of_mem _ hj)
    change read64 (copy x (write64 m (offset (stack x) a) (payload x b a)) b tail) _ = _
    rw [ih _ rest]
    simp only [List.mem_cons]
    by_cases h : k ∈ tail
    · simp [h]
    by_cases eq : k = a
    · subst a
      rw [if_neg h, if_pos (.inl rfl)]
      apply readBack
      rw [f.position (by omega : k < 160)]
      have := (x 31).isLt
      omega
    rw [if_neg h, if_neg (fun yes => h (yes.resolve_left eq))]
    apply unchanged
    intro i lt
    rw [write64, next, f.position (by omega : k + i < 160), f.position (by omega : a < 160),
        if_neg (by omega)]

private theorem copyOutside (f : Frame x) {q : Word} (outside : ¬(area x).contains q)
    (m : Memory) (b : Bases) {keys : List Nat} (subset : ∀ j ∈ keys, j ∈ positions) :
    copy x m b keys q = m q := by
  induction keys generalizing m with
  | nil => rfl
  | cons a tail ih =>
    have range := inside (subset a List.mem_cons_self)
    have rest : ∀ j ∈ tail, j ∈ positions := fun j hj => subset j (List.mem_cons_of_mem _ hj)
    change copy x (write64 m (offset (stack x) a) (payload x b a)) b tail q = _
    change ¬((stack x).toNat ≤ q.toNat ∧ q.toNat < (stack x).toNat + 160) at outside
    rw [ih _ rest, write64, f.position (by omega : a < 160), if_neg (by omega)]

theorem outsideFrame (f : Frame x) (q : Word) (outside : ¬(area x).contains q) :
    (delivered x m b).mem q = m q :=
  (copyOutside f outside (saved x m) b (keys := positions) (fun _ h => h)).trans
    (savedOutside f outside)

def argument (a : Arguments) (mem : Memory) : Nat → Option Word
  | 0 => some a.x1
  | 1 => some a.x2
  | 2 => some a.x3
  | 3 => some a.x4
  | 4 => some a.x5
  | 5 => some a.x6
  | 6 => some a.x7
  | 7 => read64 mem a.sp
  | _ => none

def descriptor (a : Arguments) (mem : Memory) (c : Nat) : Option (Word × Word) := do
  let p ← argument a mem c
  return (← read64 mem p, ← read64 mem (offset p 8))

structure Descriptors (x : Regs) (b : Bases) (a : Arguments) (mem : Memory) : Prop where
  argumentAt : ∀ c, c < 8 → argument a mem c = some (ptr x c)
  valueAt : ∀ k ∈ positions, read64 mem (offset (stack x) k) = some (payload x b k)

private theorem cases8 (hc : c < 8) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega

theorem readback (f : Frame x) :
    Descriptors x b (delivered x m b) (delivered x m b).mem := by
  have all : ∀ k ∈ positions, read64 (delivered x m b).mem (offset (stack x) k) =
      some (payload x b k) := by
    intro k hk
    exact (wordAt f hk (saved x m) b (keys := positions) (fun _ h => h)).trans (if_pos hk)
  refine ⟨?_, all⟩
  intro col hc
  rcases cases8 hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | skip
  have arg := all 0 (by decide)
  change read64 _ (stack x) = some (ptr x 7)
  simpa [offset] using arg

variable {a : Arguments} {mem : Memory}

theorem Descriptors.fields (d : Descriptors x b a mem) (hc : c < 8) :
    read64 mem (ptr x c) = some (adjusted x b c) ∧
    read64 mem (offset (ptr x c) 8) = some (x 9) := by
  rw [ptr, next]
  rcases cases8 hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨d.valueAt _ (by decide), d.valueAt _ (by decide)⟩

theorem Descriptors.decode (d : Descriptors x b a mem) (hc : c < 8) :
    descriptor a mem c = some (adjusted x b c, x 9) := by
  simp [descriptor, d.argumentAt c hc, (d.fields hc).1, (d.fields hc).2]

private theorem disjoint {a z : Region} {q : Word} (sep : a.separate z)
    (ha : a.contains q) (hz : z.contains q) : False := by
  unfold Region.separate at sep
  unfold Region.contains at *
  omega

/-- All vector data remain intact after the adapter stores, including
the two word saves above the outgoing descriptors. -/
theorem backingAfter (f : Frame x) (backing : Backing m b n rows)
    (sep : ∀ c, c < 8 → (column b n c).separate (area x)) :
    Backing (delivered x m b).mem b n rows := by
  refine ⟨backing.size, backing.fits, backing.aligned, ?_⟩
  intro j r found c hc i lt
  have inside : (column b n c).contains
      (BitVec.ofNat 64 ((b c).toNat + j * stride (ColumnMemory.wide c) + i)) := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [backing.size] at bound
    have size := Nat.mul_le_mul_right (stride (ColumnMemory.wide c))
      (show j + 1 ≤ n.kind.toNat from bound)
    rw [Nat.succ_mul] at size
    have fit := backing.fits c hc
    simp only [Region.contains, Region.stop, column, BitVec.toNat_ofNat] at fit ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [outsideFrame f _ (disjoint (sep c hc) inside), backing.initialized j r found c hc i lt]

variable {layout : Layout}

/-- Descriptor loads can follow arbitrary writes below SP and in a disjoint
totals record. The outgoing frame is above the callee's private frame. -/
theorem stable (f : Frame x) (sep : (area x).separate (totalsArea (x 0)))
    (writes : LocalWrites (delivered x m b).mem mem b n layout (x 0) (stack x)) :
    Descriptors x b (delivered x m b) mem := by
  have retained : ∀ k ∈ positions, read64 mem (offset (stack x) k) = some (payload x b k) := by
    intro k hk
    refine Eq.trans (unchanged _ ?_) ((readback (b := b) (m := m) f).valueAt k hk)
    intro i lt
    have limit := inside hk
    have inside : (area x).contains (offset (offset (stack x) k) i) := by
      rw [next, Region.contains, f.position (by omega : k + i < 160)]
      change (stack x).toNat ≤ _ ∧ _ < (stack x).toNat + 160
      omega
    by_cases eq : mem (offset (offset (stack x) k) i) = (delivered x m b).mem (offset (offset (stack x) k) i)
    · exact eq
    apply False.elim
    rcases writes.localize _ eq with totals | frame
    · exact disjoint sep inside totals
    · have cut := frameExact writes.frameFit
      have separate : (frameArea layout (stack x)).separate (area x) := .inl (Nat.le_of_eq cut)
      exact disjoint separate frame inside
  refine ⟨?_, retained⟩
  intro col hc
  rcases cases8 hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | skip
  have arg := retained 0 (by decide)
  change read64 _ (stack x) = some (ptr x 7)
  simpa [offset] using arg

def concrete (x : Regs) (b : Bases) : Cell → Option Word
  | .input c => some (ptr x c)
  | .length _ => some (x 9)
  | .data c => some (adjusted x b c)
  | _ => none

/-- Load the eighth argument at the real stack displacement rather
than treating it as a register argument. -/
theorem stackArgument (d : Descriptors x b (delivered x m b) mem)
    (ctx : Context) (s : CPU) (framed : s.frame = true)
    (room : s.layout.frameSize ≤ (stack x).toNat) :
    (frameArea s.layout (stack x)).stop = (stack x).toNat ∧
    (load ctx s 31 s.layout.frameSize).bind (concrete x b) =
      read64 mem (offset (frameArea s.layout (stack x)).base s.layout.frameSize) := by
  have same : offset (frameArea s.layout (stack x)).base s.layout.frameSize = stack x := by
    simp only [frameArea, offset, BitVec.sub_add_cancel]
  have read : read64 mem (stack x) = some (ptr x 7) := d.argumentAt 7 (by decide)
  refine ⟨frameExact room, ?_⟩
  have aligned : s.layout.frameSize % 8 = 0 := by cases s.layout <;> decide
  simp [load, framed, aligned, guard, same, read, concrete]

theorem descriptorLoads (d : Descriptors x b a mem) (hc : c < 8)
    (ctx : Context) (s : CPU) (reg : Nat) (ordinary : reg ≠ 31)
    (input : s.x reg = .input c) (shape : ctx.lengths = sliceLengths (x 9)) :
    (load ctx s reg 0).bind (concrete x b) = read64 mem (ptr x c) ∧
    (load ctx s reg 8).bind (scalar ctx) = read64 mem (offset (ptr x c) 8) := by
  have len : lengthAt ctx.lengths c = some (x 9) := by
    rw [shape]
    rcases cases8 hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp [load, ordinary, input, concrete, scalar, len, (d.fields hc).1, (d.fields hc).2]

def loadCell (a : Arguments) (mem : Memory) (j : Word) (narrow : Bool) (c : Nat) :
    Option Cell := do
  let (p, len) ← descriptor a mem c
  if j.toNat < len.toNat ∧ narrow ≠ ColumnMemory.wide c then
    let q := address p j (ColumnMemory.wide c)
    if narrow then (mem q).map Cell.byte else (read64 mem q).map Cell.word
  else none

attribute [local irreducible] delivered load transfer

/-- The source data and length fields are bytes of the eight Vec slots.
The reader follows the adapter's output pointer, rereads the descriptor
and loads the indexed element. The index can belong to any selected row.
Only tags for the current CPU and the wrapper guard are assumed here. -/
theorem adapterTransfer (f : Frame x) (v : Columns x m b n)
    (backing : Backing m b n rows)
    (cols : ∀ c, c < 8 → (column b n c).separate (area x))
    (sep : (area x).separate (totalsArea (x 0)))
    (guarded : (readLengths x m).bind (fun lens => wrapper lens (x 2) hi) = some (x 9))
    (ok : execute adapterWords x m = some a)
    (writes : LocalWrites a.mem mem b n layout (x 0) (stack x))
    (lt : j.toNat < (x 9).toNat) {r : Row} (row : (selection rows (x 2) hi)[j.toNat]? = some r)
    (ctx : Context) (s : CPU) (narrow : Bool) (dst ra rb : Nat)
    (atRow : ctx.row = some (j, r)) (data : s.x ra = .data c) (index : s.x rb = .index) :
    transfer ctx s (.indexed narrow dst ra rb) =
      (loadCell a mem j narrow c).map (s.put dst) := by
  rw [prepare f v] at ok
  cases Option.some.inj ok
  rw [v.read, Option.bind_some, wrapperGuard] at guarded
  split at guarded
  · rename_i good
    have count := Option.some.inj guarded
    have bytes := afterWrites (backingAfter f backing cols) writes
    rw [indexedTransfer bytes good (by rw [count]; exact lt) row ctx s narrow dst ra rb c atRow data index]
    have d := stable f sep writes
    by_cases hc : c < 8
    · simp [loadCell, d.decode hc, lt, readCell, hc, adjusted, pointer]
    · have outside : argument (delivered x m b) mem c = none := by
        obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hc)
        rw [eq, Nat.add_comm]
        rfl
      simp [loadCell, descriptor, outside, readCell, hc]
  · contradiction


/-- No descriptor is misaligned or wraps the address space. Even when
there are no rows, the adjusted data pointer has the correct address. -/
theorem locations (f : Frame x) (backing : Backing m b n rows)
    (good : validRange n (x 2) hi) (hc : c < 8) :
    (ptr x c).toNat % 16 = 0 ∧
    (ptr x c).toNat + 16 ≤ (stack x).toNat + 144 ∧
    (adjusted x b c).toNat = (b c).toNat + (x 2).toNat * stride (ColumnMemory.wide c) := by
  have limit := f.fit
  change (stack x).toNat + 160 = (x 31).toNat at limit
  have aligned := f.aligned
  refine ⟨?_, ?_, (good.addresses (b c) _ (backing.fits c hc)).1⟩
  all_goals
    rw [ptr, f.position (by unfold slot; omega : slot c < 160)]
    unfold slot
    omega

namespace Controls

-- Incoming SP = 0x1000. Each vector data pointer is zero. A lower bound
-- of three distinguishes the narrow and wide adjusted pointers.
private def regs : Regs
  | 31 => 0x1000 | 2 => 3 | 9 => 9 | 8 => 256 | _ => 0

private def test (words : List Nat) (col : Nat) (dropByte : Option Word := none) := do
  let a ← execute words regs (fun _ => some 0)
  descriptor a (fun p => if some p == dropByte then none else a.mem p) col

example : test adapterWords 6 = some (24, 9) := by rfl
example : test adapterWords 7 = some (3, 9) := by rfl
-- Select the assessed-fee descriptor instead of the flags descriptor.
example : test (adapterWords.set 28 0xd10083a8) 7 = some (24, 9) := by rfl
-- Move the ninth argument one word up. The callee still reads [SP].
example : test (adapterWords.set 29 0xf90007e8) 7 = some (0, 0) := by rfl
example : test adapterWords 7 (some 0xf67) = none := by rfl
example : test adapterWords 7 (some 0xfef) = none := by rfl
example : test (adapterWords.set 0 0) 7 = none := by rfl

end Controls

#print axioms Columns.read
#print axioms prepare
#print axioms outsideFrame
#print axioms readback
#print axioms Descriptors.decode
#print axioms backingAfter
#print axioms stable
#print axioms stackArgument
#print axioms descriptorLoads
#print axioms adapterTransfer
#print axioms locations
end NiuePay.A64.DescriptorMemory
