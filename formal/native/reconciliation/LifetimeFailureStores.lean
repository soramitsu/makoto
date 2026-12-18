import LifetimeFailureImage

/-!
Reservation failures publish Q0 and the sentinel before cleanup.
SP here belongs to the 288-byte reservation frame. Its caller's
result slot starts at SP+288+416. The unaligned 16-byte STUR is
represented by two successive little-endian word stores.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option format.width 200

def mark (sp lo hi : Word) (m : Memory) : Memory :=
  let low := write64 m (offset sp 712) lo
  let high := write64 low (offset sp 720) hi
  write64 high (offset sp 704) (-1)

/-- STUR Q0 with nonnegative displacement from X0, MOVN of zero
and STR of the same register to the first word at X0. -/
def publish (code : List Nat) (x0 lo hi : Word) (m : Memory) : Option Memory :=
  match code with
  | [a,b,c] =>
    let k := a / 4096 % 512
    let r := b % 32
    if k < 256 && a == 0x3c800000 + 4096*k &&
        r != 0 && r != 31 && b == 0x92800000 + r && c == 0xf9000000 + r then
      let low := write64 m (offset x0 k) lo
      let high := write64 low (offset x0 (k+8)) hi
      some (write64 high x0 (-1))
    else none
  | _ => none

private theorem plus (sp : Word) (i j : Nat) :
    offset (offset sp i) j = offset sp (i+j) := by
  simp [offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem destination (sp : Word) :
    Bridge.receipt (offset sp 288) = offset sp 704 := plus sp 288 416

theorem published (sp lo hi : Word) (m : Memory) :
    publish (words.take 3) (Bridge.receipt (offset sp 288)) lo hi m = some (mark sp lo hi m) := by
  rw [destination]
  change some (write64
    (write64 (write64 m (offset (offset sp 704) 8) lo) (offset (offset sp 704) 16) hi)
    (offset sp 704) (-1)) = _
  rw [plus,plus]
  rfl

variable {sp : Word}

private theorem position (fit : sp.toNat + 768 ≤ 2^64) {k : Nat} (hk : k < 768) :
    (offset sp k).toNat = sp.toNat + k :=
  Bytes.offsetExact (by omega)

theorem outside (fit : sp.toNat + 768 ≤ 2^64) (lo hi : Word) (m : Memory)
    (q : Word) (miss : q.toNat < sp.toNat + 704 ∨ sp.toNat + 728 ≤ q.toNat) :
    mark sp lo hi m q = m q := by
  rw [mark,write64,position fit (by decide),if_neg (by omega),
    write64,position fit (by decide),if_neg (by omega),
    write64,position fit (by decide),if_neg (by omega)]

theorem intact (fit : sp.toNat + 768 ≤ 2^64) (lo hi : Word) (m : Memory)
    {k : Nat} (hk : k < 704) : mark sp lo hi m (offset sp k) = m (offset sp k) := by
  apply outside fit
  left
  rw [position fit (by omega)]
  omega

theorem marked (fit : sp.toNat + 768 ≤ 2^64) (lo hi : Word) (m : Memory) :
    read64 (mark sp lo hi m) (offset sp 704) = some (-1) ∧
    read64 (mark sp lo hi m) (offset sp 712) = some lo ∧
    read64 (mark sp lo hi m) (offset sp 720) = some hi := by
  refine ⟨readBack _ _ _ ?_,littleEndian ?_,littleEndian ?_⟩
  · rw [position fit (by decide)]
    omega
  · intro i hi'
    rw [plus,mark,write64,position fit (by decide),position fit (by omega),if_neg (by omega),
      write64,position fit (by decide),position fit (by omega),if_neg (by omega),
      write64,position fit (by decide),position fit (by omega),if_pos (by omega),
      ← Nat.add_assoc sp.toNat 712 i,Nat.add_sub_cancel_left]
  · intro i hi'
    rw [plus,mark,write64,position fit (by decide),position fit (by omega),if_neg (by omega),
      write64,position fit (by decide),position fit (by omega),if_pos (by omega),
      ← Nat.add_assoc sp.toNat 720 i,Nat.add_sub_cancel_left]

theorem rejected (fit : sp.toNat + 768 ≤ 2^64) (lo hi : Word) (m : Memory) :
    Bridge.Edges.reserve (mark sp lo hi m) (offset sp 288) = some 270 := by
  have flag : read64 (mark sp lo hi m) (Bridge.receipt (offset sp 288)) = some (-1) := by
    rw [destination]
    exact (marked fit lo hi m).1
  exact (Bridge.Edges.flag flag).mpr (by decide)

theorem ledger (fit : sp.toNat + 768 ≤ 2^64) (lo hi : Word) {m : Memory} {s : Totals}
    (before : RecordMemory.Represents m (Bridge.record (offset sp 288)) s) :
    RecordMemory.Represents (mark sp lo hi m) (Bridge.record (offset sp 288)) s := by
  refine ⟨before.toValid,?_⟩
  intro i hi'
  rw [← before.bytes i hi',Bridge.record,plus,plus]
  exact intact fit lo hi m (by omega)

#print axioms destination
#print axioms published
#print axioms outside
#print axioms intact
#print axioms marked
#print axioms rejected
#print axioms ledger
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Failure
