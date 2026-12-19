import LinkedAdapter

/-!
Derive a prepared call from the vector header and byte-backed input at
the caller. The timed closure's running ledger starts at its SP. Below
it reside the adapter's 160 bytes and the callee's 544 bytes.
-/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def apart (base : Word) (start size : Nat) :=
  start + size ≤ base.toNat - 704 ∨ base.toNat + 96 ≤ start

structure Layout (m : Memory) (base header n : Word) (b : Bases) (data : Data) : Prop where
  room : 704 ≤ base.toNat
  aligned : base.toNat % 16 = 0
  headerFit : header.toNat + 192 ≤ 2^64
  headerAligned : header.toNat % 8 = 0
  headerApart : apart base header.toNat 192
  pointers : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset header (24*c + 8 + i)) = some (lane (b c) i)
  lengths : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset header (24*c + 16 + i)) = some (lane n i)
  source : Backing m b (Driver.full n) data
  columns : ∀ c, c < 8 → apart base (b c).toNat (n.toNat * stride c)

/-- Projection of the argument and preserved registers at BL. The batch
does not assume values for the omitted caller-saved scratch registers. -/
def registers (a : Setup) (lr : Word) : Regs
  | 0 => a.totals
  | 1 => a.x1
  | 2 => a.x2
  | 3 => a.x3
  | 4 => a.x4
  | 5 => a.x5
  | 6 => a.x6
  | 7 => a.x7
  | 29 => a.fp
  | 30 => lr
  | 31 => a.sp
  | r => a.kept r

def inputs (x : Regs) (b : Bases) : Arguments.Inputs :=
  let pair := fun c => (adjusted x b c, x 9)
  ⟨pair 0, pair 1, pair 2, pair 3, pair 4, pair 5, pair 6, pair 7⟩

def part (x : Regs) (m : Memory) (b : Bases) (data : Data) (lr : Word) : Chain.Part :=
  let a := delivered x m b
  ⟨a.mem, registers a lr, a.sp, ptr x 7, inputs x b, data⟩

structure Incoming (x : Regs) (base header lo hi : Word) : Prop where
  totals : x 0 = base
  start : x 2 = lo
  columns : x 8 = header
  count : x 9 = hi - lo
  stack : x 31 = base

variable {x : Regs} {m : Memory} {b : Bases} {data : Data}
    {base header n lo hi : Word} {c : Nat}

theorem setup (valid : Layout m base header n b data) (entry : Incoming x base header lo hi) :
    Frame x ∧ execute setupWords x m = some (delivered x m b) := by
  have room := valid.room
  have f : Frame x := ⟨by rw [entry.stack]; omega, by rw [entry.stack]; exact valid.aligned⟩
  refine ⟨f, measured f ?_⟩
  have fit := f.fit
  have separate := valid.headerApart
  unfold apart at separate
  rw [entry.stack] at fit
  constructor
  · rw [entry.columns]; exact valid.headerFit
  · rw [entry.columns]; exact valid.headerAligned
  · rw [entry.columns, entry.stack]; omega
  · rw [entry.columns]; exact valid.pointers

private theorem register (x : Regs) (m : Memory) (b : Bases) (lr : Word) (hc : c < 8) :
    Arguments.pointer (registers (delivered x m b) lr) (ptr x 7) c = ptr x c ∧
    (inputs x b).slot c = (adjusted x b c, x 9) := by
  have cases8 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩

theorem kept (x : Regs) (m : Memory) (b : Bases) (data : Data) (lr : Word) {r : Nat}
    (low : 18 ≤ r) (high : r ≤ 28) : (part x m b data lr).x r = x r := by
  have cases11 : r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
      r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 := by omega
  rcases cases11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem startAt (entry : Incoming x base header lo hi) (b : Bases) (hc : c < 8) :
    (inputs x b).bases c = Bytes.address b c lo.toNat 0 := by
  rw [Arguments.Inputs.bases, (register x (fun _ => none) b 0 hc).2]
  change adjusted x b c = _
  rw [adjusted, entry.start, adjustedBase, Bytes.address]
  have isWide : (0 < c && c < 7) = true ↔ ¬ (c = 0 ∨ c = 7) := by simp; omega
  apply BitVec.eq_of_toNat_eq
  simp only [stride, isWide, BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases short : c = 0 ∨ c = 7
  · simp [short, Nat.mod_eq_of_lt lo.isLt]
  · simp [short, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem stillBacked (valid : Layout m base header n b data)
    (entry : Incoming x base header lo hi) (f : Frame x) :
    Backing (delivered x m b).mem b (Driver.full n) data := by
  apply Bytes.stable valid.source
  intro j hj q lower upper
  apply outsideFrame f
  have sep := valid.columns j hj
  have fit := f.fit
  change q.toNat < (b j).toNat + n.toNat * stride j at upper
  rw [entry.stack] at fit
  unfold outside apart at *
  rw [entry.stack]
  omega

theorem prepared (valid : Layout m base header n b data)
    (entry : Incoming x base header lo hi) (active : lo.toNat < hi.toNat)
    (bound : hi.toNat ≤ n.toNat) (lr : Word) :
    Driver.Prepared base n b data lo hi (part x m b data lr) := by
  have f := (setup valid entry).1
  have fit := f.fit
  rw [entry.stack] at fit
  have room := valid.room
  have align := valid.aligned
  have len : (inputs x b).lengths = Driver.full (hi - lo) := by
    rw [← entry.count]; rfl
  refine ⟨entry.totals, ?_, ?_, stillBacked valid entry f, ?_, len, fun j hj => startAt entry b hj⟩
  · change Arguments.Convention (delivered x m b).mem (registers (delivered x m b) lr)
        (stack x) (ptr x 7) (inputs x b)
    refine ⟨by omega, by omega, by omega, stackWord f m b, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [(register x m b lr hj).1]
      have pos := f.position (k := slot j) (by unfold slot; omega)
      change _ ∧ _ ∧ _ ∧ Stores.Separate (x 0) _ _
      rw [ptr, pos, entry.totals]
      unfold slot Arguments.Private Stores.Separate
      omega
    · intro j hj
      rw [(register x m b lr hj).1, (register x m b lr hj).2]
      exact (fields f m b hj).1
    · intro j hj
      rw [(register x m b lr hj).1, (register x m b lr hj).2]
      exact (fields f m b hj).2
    · intro _ j hj
      have sep := valid.columns j hj
      have start : (Bytes.address b j lo.toNat 0).toNat = (b j).toNat + lo.toNat * stride j :=
        (location valid.source j lo.toNat 0 hj (Nat.lt_of_lt_of_le active bound)
          (by unfold stride; split <;> decide)).1
      have size : (inputs x b).lengths.kind.toNat = hi.toNat - lo.toNat := by
        rw [len]; change (hi - lo).toNat = _; rw [BitVec.toNat_sub]; omega
      have within := Nat.mul_le_mul_right (stride j) bound
      rw [startAt entry b hj, start, size]
      unfold apart at sep
      unfold Arguments.Private
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt active)]
      omega
  · change Stores.Separate base ((stack x).toNat - 544) 552
    unfold Stores.Separate
    omega
  · intro j hj
    have sep := valid.columns j hj
    unfold apart at sep
    unfold Stores.Separate
    omega

#print axioms setup
#print axioms kept
#print axioms prepared
end NiuePay.A64.Residual.Adapter
