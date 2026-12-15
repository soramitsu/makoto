import Timed
import RecordMemory
import DescriptorMemory

/-!
The normal path through the Rust timing closure. The 176-byte frame
contains the 96-byte running record, two temporary assertion records
and six saved registers. The capture is staged in the expected-value
slot before the first call. The suffix reads the completed record into
registers and writes a different limb order to the Rust result buffer.

Memory is byte addressed. The Rust layouts, incoming register meanings,
exclusive write permissions and subset instruction semantics are assumptions.
-/
namespace NiuePay.A64.ClosureFrame
open NiuePay.Batch ColumnMemory RecordMemory
abbrev Regs := DescriptorMemory.Regs
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def prefixWords : List Nat := [
  0xd102c3ff, 0xa90857f6, 0xa9094ff4, 0xa90a7bfd, 0x910283fd, 0xaa0803f3,
  0x6f00e400, 0xad0203e0, 0xad0103e0, 0xad0003e0, 0xf9400008, 0xf81d03a8,
  0xd100c3a8, 0xf85d03b4]

def suffixWords : List Nat := [
  0xa94027e8, 0xa9412fea, 0xa94237ec, 0xa9433fee, 0xa94443f1, 0xa94503e1,
  0xa900266a, 0xa9012e6c, 0xa902366e, 0xa9043e68, 0xa9034670, 0xa9050660,
  0xa94a7bfd, 0xa9494ff4, 0xa94857f6, 0x9102c3ff, 0xd65f03c0]

def sp (x : Regs) := x 31 - 176
def area (x : Regs) : Region := ⟨sp x, 176⟩
def savedArea (x : Regs) : Region := ⟨offset (sp x) 128, 48⟩
def Stable (x : Regs) (m last : Memory) := ∀ q, (savedArea x).contains q → last q = m q

structure Frame (x : Regs) : Prop where
  room : 176 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0
  captureFits : (x 0).toNat + 8 ≤ 2^64
  captureAligned : (x 0).toNat % 8 = 0
  capture : (area x).separate ⟨x 0, 8⟩
  output : Valid (x 8)
  apart : (area x).separate (totalsArea (x 8))

variable {x : Regs} {m last : Memory} {cols : Word} {t : Totals} {i k : Nat}

theorem spBounds (f : Frame x) :
    (sp x).toNat + 176 = (x 31).toNat ∧ (sp x).toNat % 16 = 0 := by
  have le : (176 : Word) ≤ x 31 := BitVec.le_def.mpr f.room
  have := f.aligned
  have := f.room
  rw [sp, BitVec.toNat_sub_of_le le]
  change ((x 31).toNat - 176) + 176 = _ ∧ ((x 31).toNat - 176) % 16 = 0
  omega

theorem Frame.position (f : Frame x) (hk : k < 176) :
    (offset (sp x) k).toNat = (sp x).toNat + k := by
  have := (spBounds f).1
  have := (x 31).isLt
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem Frame.valid (f : Frame x) : Valid (sp x) := by
  have := spBounds f
  have := (x 31).isLt
  constructor <;> omega

theorem stableStep (f : Frame x) (h : Stable x m last) (u : Totals) :
    Stable x m (writeFields last (sp x) u slots) := by
  intro q hq
  change (offset (sp x) 128).toNat ≤ q.toNat ∧ _ at hq
  rw [f.position (by decide)] at hq
  rw [byteImage f.valid _ _ (.refl slots), if_neg (by omega)]
  exact h q (by simpa only [Region.contains, savedArea, f.position (by decide : 128 < 176)] using hq)

private def savedSlots : List Nat := [128, 136, 144, 152, 160, 168]

private def register : Nat → Nat
  | 128 => 22 | 136 => 21 | 144 => 20 | 152 => 19 | 160 => 29 | _ => 30

private def saves (x : Regs) (m : Memory) (ks : List Nat) :=
  ks.foldl (fun mem k => write64 mem (offset (sp x) k) (x (register k))) m

private def zeroOrder : List Nat := [64,72,80,88,32,40,48,56,0,8,16,24]
private theorem zeroPerm : zeroOrder.Perm slots := by decide

private def zeroed (x : Regs) (m : Memory) :=
  writeFields (saves x m savedSlots) (sp x) blank zeroOrder

def startMem (x : Regs) (m : Memory) (cols : Word) :=
  write64 (zeroed x m) (offset (sp x) 112) cols

private theorem savesOutside (f : Frame x) (q : Word) (away : ¬(area x).contains q)
    {ks : List Nat} (ok : ∀ j ∈ ks, j + 8 ≤ 176) :
    saves x m ks q = m q := by
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176) at away
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    have := ok k List.mem_cons_self
    have rest : ∀ j ∈ ks, j + 8 ≤ 176 := fun j hj => ok j (List.mem_cons_of_mem _ hj)
    unfold saves at *
    rw [List.foldl_cons, ih rest, write64, f.position (by omega : k < 176), if_neg (by omega)]

private theorem zeroOutside (f : Frame x) (q : Word) (away : ¬(area x).contains q) :
    zeroed x m q = m q := by
  have out := savesOutside (m := m) f q away (ks := savedSlots) (by decide)
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176) at away
  rw [zeroed, byteImage f.valid _ _ zeroPerm, if_neg (by omega), out]

theorem outsideFrame (f : Frame x) (q : Word) (away : ¬(area x).contains q) :
    startMem x m cols q = m q := by
  have out := zeroOutside (m := m) f q away
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176) at away
  rw [startMem, write64, f.position (by decide), if_neg (by omega), out]

private theorem unchanged {a z : Memory} (p : Word)
    (eq : ∀ i, i < 8 → a (offset p i) = z (offset p i)) :
    read64 a p = read64 z p := by
  unfold read64
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]

private theorem captureLoad (f : Frame x) :
    read64 (zeroed x m) (x 0) = read64 m (x 0) := by
  apply unchanged
  intro i hi
  apply zeroOutside f
  have fit := f.captureFits
  have sep : (area x).stop ≤ (x 0).toNat ∨ (x 0).toNat + 8 ≤ (area x).base.toNat := f.capture
  rw [Region.contains, offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

private def put (x : Regs) (d : Nat) (v : Word) : Regs :=
  fun k => if k == d then v else x k

private def pair (m : Memory) (p : Word) (k : Nat) (a b : Word) :=
  write64 (write64 m (offset p k) a) (offset p (k+8)) b

structure Setup where
  sp : Word
  fp : Word
  x19 : Word
  x20 : Word
  mem : Memory

def prepared (x : Regs) (m : Memory) (cols : Word) : Setup :=
  ⟨sp x, offset (sp x) 160, x 8, cols, startMem x m cols⟩

/-- Every supported vector store requires an earlier MOVI setting Q0
to zero. Each STP of two Q registers writes four complete 64-bit lanes. -/
private def prologue : List Nat → Regs → Memory → Bool → Option Setup
  | [], x, m, _ => some ⟨x 31, x 29, x 19, x 20, m⟩
  | w :: rest, x, m, clear =>
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 1024 % 32
    let imm := w / 1024 % 4096
    let k := w / 32768 % 128
    let next := fun y => prologue rest y m clear
    if w / 0x400000 == 0xd1000000 / 0x400000 then
      next (put x d (x a - BitVec.ofNat 64 imm))
    else if w / 0x400000 == 0x91000000 / 0x400000 then
      next (put x d (offset (x a) imm))
    else if w / 0x400000 == 0xa9000000 / 0x400000 && k < 64 && d != 31 && b != 31 then
      prologue rest x (pair m (x a) (8*k) (x d) (x b)) clear
    else if w == 0xaa0803f3 then next (put x 19 (x 8))
    else if w == 0x6f00e400 then prologue rest x m true
    else if w == 0xad0003e0 + k*32768 && k < 64 && clear then
      prologue rest x (pair (pair m (x 31) (16*k) 0 0) (x 31) (16*k+16) 0 0) clear
    else if w == 0xf9400008 then do next (put x 8 (← read64 m (x 0)))
    else if w == 0xf81d03a8 then prologue rest x (write64 m (x 29 - 48) (x 8)) clear
    else if w == 0xf85d03b4 then do next (put x 20 (← read64 m (x 29 - 48)))
    else none

def start (words : List Nat) (x : Regs) (m : Memory) := prologue words x m false

private theorem preReduce (x : Regs) (m : Memory) :
    start prefixWords x m = (do
      let cols ← read64 (zeroed x m) (x 0)
      let p := offset (sp x) 160 - 48
      let mem := write64 (zeroed x m) p cols
      let staged ← read64 mem p
      return ⟨sp x, offset (sp x) 160, x 8, staged, mem⟩) := by rfl

theorem initial (f : Frame x) (cap : read64 m (x 0) = some cols) :
    start prefixWords x m = some (prepared x m cols) ∧ Represents (startMem x m cols) (sp x) blank := by
  have addr : offset (sp x) 160 - 48 = offset (sp x) 112 := by
    simp only [offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have limit : (offset (sp x) 112).toNat + 8 ≤ 2^64 := by
    rw [f.position (by decide)]
    have := spBounds f
    have := (x 31).isLt
    omega
  constructor
  · rw [preReduce, captureLoad f, cap]
    simp only [bind, Option.bind_some, addr, readBack _ _ _ limit]
    rfl
  · refine ⟨f.valid, ?_⟩
    intro i hi
    rw [startMem, write64, f.position (by decide), f.position (by omega : i < 176),
        if_neg (by omega)]
    exact (orderedWriteback f.valid _ blank zeroPerm).1.bytes i hi


/-- Rust places each low limb before the high limb, then returns the
two counters before the last wide payment amount. Use Totals here only
as a carrier for the twelve words written at successive byte offsets. -/
def tuple (t : Totals) : Totals :=
  ⟨t.sl, t.sh, t.cl, t.ch, t.wl, t.wh, t.ql, t.qh, t.m, t.p, t.pl, t.ph⟩

def readTuple (m : Memory) (p : Word) : Option Totals := do
  let z ← readTotals m p
  return ⟨z.qh, z.sh, z.m, z.ch, z.sl, z.wh, z.cl, z.ql, z.p, z.wl, z.pl, z.ph⟩

private def order : List Nat := [0,8,16,24,32,40,64,72,48,56,80,88]
private theorem tuplePerm : order.Perm slots := by decide

def output (x : Regs) (last : Memory) (t : Totals) :=
  writeFields last (x 8) (tuple t) order

theorem observe (f : Frame x) (last : Memory) (t : Totals) :
    readTuple (output x last t) (x 8) = some t := by
  rw [readTuple, output, (orderedWriteback f.output last (tuple t) tuplePerm).2.1]
  rfl

private theorem saveBounds (hk : k ∈ savedSlots) :
    128 ≤ k ∧ k + 8 ≤ 176 ∧ k % 8 = 0 := by
  simp [savedSlots] at hk
  omega

private theorem position (f : Frame x) (hk : k ∈ savedSlots) (hi : i < 8) :
    (offset (offset (sp x) k) i).toNat = (sp x).toNat + k + i := by
  have := saveBounds hk
  rw [show offset (offset (sp x) k) i = offset (sp x) (k+i) by
        simp [offset, BitVec.add_assoc, BitVec.ofNat_add],
      f.position (by omega), Nat.add_assoc]

private theorem saveBytes (f : Frame x) (hk : k ∈ savedSlots) (hi : i < 8)
    {ks : List Nat} (ok : ∀ j ∈ ks, j ∈ savedSlots) :
    let q := offset (offset (sp x) k) i
    saves x m ks q = if k ∈ ks then some (lane (x (register k)) i) else m q := by
  have := saveBounds hk
  induction ks generalizing m with
  | nil => rfl
  | cons j ks ih =>
    have := saveBounds (ok j List.mem_cons_self)
    have rest : ∀ l ∈ ks, l ∈ savedSlots := fun l hl => ok l (List.mem_cons_of_mem _ hl)
    dsimp only [saves, List.foldl_cons] at ih ⊢
    rw [ih rest, write64, position f hk hi, f.position (by omega : j < 176)]
    by_cases eq : k = j
    · subst j
      rw [if_pos (by omega : (sp x).toNat + k ≤ _ ∧ _ < (sp x).toNat + k + 8),
          Nat.add_sub_cancel_left, if_pos List.mem_cons_self]
      simp
    · rw [if_neg (by omega : ¬ ((sp x).toNat + j ≤ _ ∧ _ < (sp x).toNat + j + 8))]
      simp [eq]

/-- The six words at offsets 128 through 168 survive the zeroing, the
capture staging, any calls preserving the saved area, and the final
stores into the separate Rust tuple buffer. -/
theorem restore (f : Frame x) (stable : Stable x (startMem x m cols) last)
    (t : Totals) (hk : k ∈ savedSlots) :
    read64 (output x last t) (offset (sp x) k) = some (x (register k)) := by
  apply littleEndian
  intro i hi
  let q := offset (offset (sp x) k) i
  have atQ : q.toNat = (sp x).toNat + k + i := position f hk hi
  have := saveBounds hk
  have inSave : (savedArea x).contains q := by
    change (offset (sp x) 128).toNat ≤ q.toNat ∧ q.toNat < (offset (sp x) 128).toNat + 48
    rw [f.position (by decide)]
    omega
  have outside : ¬(totalsArea (x 8)).contains q := by
    have sep : (sp x).toNat + 176 ≤ (x 8).toNat ∨ (x 8).toNat + 96 ≤ (sp x).toNat := f.apart
    change ¬ ((x 8).toNat ≤ q.toNat ∧ q.toNat < (x 8).toNat + 96)
    omega
  change output x last t q = _
  rw [output, (orderedWriteback f.output last (tuple t) tuplePerm).2.2 _ outside,
      stable q inSave, startMem, write64, f.position (by decide), if_neg (by omega),
      zeroed, byteImage f.valid _ _ zeroPerm, if_neg (by omega)]
  exact (saveBytes (m := m) f hk hi (ks := savedSlots) (fun _ h => h)).trans (if_pos hk)

structure Return where
  sp : Word
  x19 : Word
  x20 : Word
  x21 : Word
  x22 : Word
  fp : Word
  lr : Word
  target : Word
  mem : Memory

def returned (x : Regs) (last : Memory) (t : Totals) : Return :=
  ⟨x 31, x 19, x 20, x 21, x 22, x 29, x 30, x 30, output x last t⟩

/-- Decode nonnegative offset LDP/STP pairs without writeback. Each
store reads the current register bank and each load updates that bank.
The terminal RET observes its encoded register. -/
def finish : List Nat → Regs → Memory → Option Return
  | [], _, _ => none
  | w :: rest, y, m =>
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 1024 % 32
    let k := w / 32768 % 128
    let pairOk := k < 64 && d != 31 && b != 31
    if w / 0x400000 == 0xa9400000 / 0x400000 && pairOk && d != b then do
      let u ← read64 m (offset (y a) (8*k))
      let v ← read64 m (offset (y a) (8*k+8))
      finish rest (put (put y d u) b v) m
    else if w / 0x400000 == 0xa9000000 / 0x400000 && pairOk then
      finish rest y (pair m (y a) (8*k) (y d) (y b))
    else if w / 0x400000 == 0x91000000 / 0x400000 then
      finish rest (put y d (offset (y a) (w / 1024 % 4096))) m
    else if w == 0xd65f0000 + 32*a && a != 31 && rest.isEmpty then
      some ⟨y 31, y 19, y 20, y 21, y 22, y 29, y 30, y a, m⟩
    else none

private theorem postReduce (y : Regs) (m : Memory) :
    finish suffixWords y m = (do
      let m0 ← read64 m (offset (y 31) 0)
      let sh ← read64 m (offset (y 31) 8)
      let sl ← read64 m (offset (y 31) 16)
      let ch ← read64 m (offset (y 31) 24)
      let cl ← read64 m (offset (y 31) 32)
      let wh ← read64 m (offset (y 31) 40)
      let wl ← read64 m (offset (y 31) 48)
      let p ← read64 m (offset (y 31) 56)
      let qh ← read64 m (offset (y 31) 64)
      let ql ← read64 m (offset (y 31) 72)
      let ph ← read64 m (offset (y 31) 80)
      let pl ← read64 m (offset (y 31) 88)
      let t : Totals := ⟨m0, sh, sl, ch, cl, wh, wl, p, qh, ql, ph, pl⟩
      let mem := writeFields m (y 19) (tuple t) order
      let fp ← read64 mem (offset (y 31) 160)
      let lr ← read64 mem (offset (y 31) 168)
      let x20 ← read64 mem (offset (y 31) 144)
      let x19 ← read64 mem (offset (y 31) 152)
      let x22 ← read64 mem (offset (y 31) 128)
      let x21 ← read64 mem (offset (y 31) 136)
      return ⟨offset (y 31) 176, x19, x20, x21, x22, fp, lr, lr, mem⟩) := by rfl

/-- The same record read used by the final ledger theorem supplies all
twelve loads. The middle of the closure only has to preserve the result
pointer, SP and the saved bytes in the upper 48 bytes of this frame. -/
theorem result (f : Frame x) (stable : Stable x (startMem x m cols) last)
    (read : readTotals last (sp x) = some t)
    (y : Regs) (stack : y 31 = sp x) (out : y 19 = x 8) :
    finish suffixWords y last = some (returned x last t) ∧
    Represents (output x last t) (x 8) (tuple t) ∧
    ∀ q, ¬(totalsArea (x 8)).contains q → output x last t q = last q := by
  have stored := orderedWriteback f.output last (tuple t) tuplePerm
  refine ⟨?_, stored.1, stored.2.2⟩
  have saved := fun {k : Nat} => restore (k := k) f stable t
  unfold output at saved
  simp only [readTotals, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
  obtain ⟨_, a, _, b, _, c, _, d, _, e, _, g, _, h, _, j, _, l, _, n, _, o, _, p, rfl⟩ := read
  rw [postReduce, stack, out]
  have old : offset (sp x) 176 = x 31 := BitVec.sub_add_cancel _ _
  simp only [bind, a, b, c, d, e, g, h, j, l, n, o, p, Option.bind_some, old]
  simp only [saved (by decide : 160 ∈ savedSlots), saved (by decide : 168 ∈ savedSlots),
             saved (by decide : 144 ∈ savedSlots), saved (by decide : 152 ∈ savedSlots),
             saved (by decide : 128 ∈ savedSlots), saved (by decide : 136 ∈ savedSlots),
             Option.bind_some]
  rfl

namespace Controls

private def regs : Regs
  | 0 => 0x3000 | 8 | 19 => 0x2000 | 31 => 0x1000 | _ => 0

private def pattern : Memory := fun p => some (p.extractLsb' 0 8)

-- An uninitialized capture cannot be staged. A missing MOVI leaves Q0
-- undefined, and a wrong destination prevents x20 receiving the capture.
example : start prefixWords regs (fun _ => none) = none := by rfl
example : start (prefixWords.set 6 0xaa0803f3) regs pattern = none := by rfl
example : (start prefixWords regs pattern).map Setup.x20 = some 0x0706050403020100 := by rfl
example : (start (prefixWords.set 13 0xf85d03b5) regs pattern) = none := by rfl

-- Replacing x10 by x11 sources the first returned byte from offset 24.
example : (finish suffixWords regs pattern).bind (fun r => r.mem 0x2000) = some 16 := by rfl
example : (finish (suffixWords.set 6 0xa900266b) regs pattern).bind
    (fun r => r.mem 0x2000) = some 24 := by rfl

-- A RET through FP observes a different address even though LR is restored.
example : (finish suffixWords regs pattern).map Return.target = some 0xafaeadacabaaa9a8 := by rfl
example : (finish (suffixWords.set 16 0xd65f03a0) regs pattern).map Return.target =
    some 0xa7a6a5a4a3a2a1a0 := by rfl

end Controls

#print axioms spBounds
#print axioms stableStep
#print axioms outsideFrame
#print axioms initial
#print axioms observe
#print axioms restore
#print axioms result

end NiuePay.A64.ClosureFrame
