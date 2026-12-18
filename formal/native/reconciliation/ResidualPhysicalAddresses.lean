import ResidualPhysical

/-!
Give the address cells a numerical interpretation at the caller's
actual bases. Immutable slice data can overlap. As in ResidualBytes,
the backing and separation of the writable regions are external.
-/
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure Layout where
  x : Bank
  vec : Bank
  last : Word
  bottom : Word
  data : Bytes.Bases

def Layout.descriptor (b : Layout) (j : Nat) : Word :=
  if j = 7 then b.last else b.x (j+1)

def value (b : Layout) (ctx : Context) : Cell → Option Word
  | .dead => none
  | .savedX j => some (b.x j)
  | .savedD j => some (b.vec j)
  | .column j => some (b.data j)
  | .descriptor j => some (b.descriptor j)
  | .ledger => some (b.x 0)
  | c => some (c.number ctx)

def fitsSlots (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ base.toNat + size*8 ≤ 2^64

structure Fits (b : Layout) : Prop where
  descriptors : ∀ j, j < 8 → fitsSlots (b.descriptor j) 2
  output : fitsSlots (b.x 0) 12
  frame : fitsSlots b.bottom 69
  aligned : b.bottom.toNat % 16 = 0

def slot (base : Word) (j : Nat) : Word := base + BitVec.ofNat 64 (j*8)

def exactSlot (base : Word) (j : Nat) : Prop :=
  (slot base j).toNat = base.toNat + j*8 ∧
  (slot base j).toNat % 8 = 0 ∧ (slot base j).toNat + 8 ≤ 2^64

private theorem located {base : Word} {size : Nat} (ok : fitsSlots base size)
    (j : Nat) (h : j < size) : exactSlot base j := by
  obtain ⟨align, fits⟩ := ok
  unfold exactSlot slot
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j*8 < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega, by omega⟩

-- Slot 68 is the caller's stack argument. The interior exclusively owns
-- slots 0..47, and the D and X save pairs exclusively own 48..67.
theorem locations (b : Layout) (ok : Fits b) :
    (∀ j, j ≤ 68 → exactSlot b.bottom j) ∧
    (∀ j, j < 12 → exactSlot (b.x 0) j) ∧
    (∀ c, c < 8 → ∀ j, j < 2 → exactSlot (b.descriptor c) j) :=
  ⟨fun j h => located ok.frame j (by omega), located ok.output,
   fun c hc => located (ok.descriptors c hc)⟩

-- Every indexed instruction consumes a column base and the unmodified
-- cursor. Interpret its effective address and bytes in the same memory
-- as the caller-supplied row. No relationship between distinct bases
-- is needed to show this equality.
theorem indexed (b : Layout) (ctx : Context) (s : CPU) (a k c : Nat)
    (base : s.x a = .column c) (index : s.x k = .index)
    (m : Bytes.Memory) (rows : Bytes.Data) (backed : Bytes.Backing m b.data ctx.n rows)
    (hc : c < 8) (hi : ctx.i.toNat < ctx.n.kind.toNat) (row : ctx.row = rows ctx.i.toNat) :
    value b ctx (s.x a) = some (b.data c) ∧ value b ctx (s.x k) = some ctx.i ∧
    ∀ j, j < Bytes.stride c →
      (Bytes.address b.data c ctx.i.toNat j).toNat = Bytes.atByte b.data c ctx.i.toNat j ∧
      m (Bytes.address b.data c ctx.i.toNat j) = some (Bytes.field ctx.row c j) := by
  rw [base, index, row]
  exact ⟨rfl, rfl, fun j hj => ⟨(Bytes.location backed c _ j hc hi hj).1,
    Bytes.readByte backed c _ j hc hi hj⟩⟩

theorem roundtrip (ctx : Context) (h : Head) (d : Totals) :
    loop ctx h (resume h d) = some (.loop h ctx.i d) := by
  cases h <;> rfl

#print axioms locations
#print axioms indexed
#print axioms roundtrip
end NiuePay.A64.Residual.Physical
