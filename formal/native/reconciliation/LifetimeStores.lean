import LifetimeMemory

/-!
Words 220 through 223 materialize the two arguments for the assertion
after destruction. The former headers and scratch slot can be reused.
A pair consists of one count and one status byte. None of the seven
padding bytes following either status participates in the comparison.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory
open DescriptorMemory (Regs)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option format.width 200

private def str (r n : Nat) := 0xf9000000 + n/8*1024 + 31*32 + r
private def strb (r n : Nat) := 0x39000000 + n*1024 + 31*32 + r

theorem encodings : (Boundary.Image.caller.drop 220).take 4 =
    [str 28 224,strb 19 232,str 25 416,strb 31 424] := by decide +kernel

private def writeByte (m : Memory) (dst x : Word) : Memory :=
  fun q => if q.toNat = dst.toNat then some (lane x 0) else m q

/-- SP-relative unsigned-immediate STR and STRB. Register 31 is the
zero register when it supplies the value, and SP as the address base. -/
def issue (y : Regs) : List Nat → Memory → Option Memory
  | [], m => some m
  | w::ws, m =>
    let r := w % 32
    let data := if r = 31 then 0 else y r
    let k := w / 1024 % 4096
    if w = str r (8*k) then issue y ws (write64 m (offset (y 31) (8*k)) data)
    else if w = strb r k then issue y ws (writeByte m (offset (y 31) k) data)
    else none

def stores (y : Regs) (m : Memory) : Memory :=
  let a := write64 m (offset (y 31) 224) (y 28)
  let b := writeByte a (offset (y 31) 232) (y 19)
  let c := write64 b (offset (y 31) 416) (y 25)
  writeByte c (offset (y 31) 424) 0

theorem issued (y : Regs) (m : Memory) :
    issue y ((Boundary.Image.caller.drop 220).take 4) m = some (stores y m) := by
  rw [encodings]
  rfl

variable {y : Regs} {v : Vectors} {b : Bases}

theorem contents (l : Bridge.Layout (y 31) v b) (m : Memory) {k : Nat} (hk : k < 768) :
    stores y m (offset (y 31) k) =
      if k = 424 then some 0
      else if 416 ≤ k ∧ k < 424 then some (lane (y 25) (k - 416))
      else if k = 232 then some (lane (y 19) 0)
      else if 224 ≤ k ∧ k < 232 then some (lane (y 28) (k - 224))
      else m (offset (y 31) k) := by
  simp only [stores,writeByte,write64,l.position hk,l.position (show 224 < 768 by decide),
    l.position (show 232 < 768 by decide),l.position (show 416 < 768 by decide),
    l.position (show 424 < 768 by decide),Nat.add_assoc,Nat.add_le_add_iff_left,
    Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff,Nat.add_sub_add_left]
  rfl

/-- Includes all the padding in the two stored tuples. -/
theorem intact (l : Bridge.Layout (y 31) v b) (m : Memory) {k : Nat} (hk : k < 768)
    (miss : k < 224 ∨ 233 ≤ k ∧ k < 416 ∨ 425 ≤ k) :
    stores y m (offset (y 31) k) = m (offset (y 31) k) := by
  rw [contents l m hk,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem untouched (l : Bridge.Layout (y 31) v b) (m : Memory) {k : Nat} (hk : k < 768)
    (outside : k < 224 ∨ 672 ≤ k) :
    stores y m (offset (y 31) k) = m (offset (y 31) k) :=
  intact l m hk (by omega)

theorem readback (l : Bridge.Layout (y 31) v b) (m : Memory) :
    let post := stores y m
    read64 post (offset (y 31) 224) = some (y 28) ∧
    post (offset (y 31) 232) = some (lane (y 19) 0) ∧
    read64 post (offset (y 31) 416) = some (y 25) ∧
    post (offset (y 31) 424) = some 0 := by
  have join (i j : Nat) : offset (offset (y 31) i) j = offset (y 31) (i+j) := by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  dsimp only
  refine ⟨littleEndian ?_,?_,littleEndian ?_,?_⟩
  · intro j hj
    rw [join,contents l m (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · rw [contents l m (by decide)]
    rfl
  · intro j hj
    rw [join,contents l m (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · rw [contents l m (by decide)]
    rfl

theorem comparison (l : Bridge.Layout (y 31) v b) (m : Memory) :
    let post := stores y m
    (read64 post (offset (y 31) 224) = read64 post (offset (y 31) 416) ∧
      post (offset (y 31) 232) = post (offset (y 31) 424)) ↔
    Bridge.Edges.next (y 19) (y 28) (y 25) = 228 := by
  obtain ⟨count,status,length,zero⟩ := readback l m
  dsimp only
  rw [count,status,length,zero,Option.some.injEq,Option.some.injEq,Bridge.Edges.next,
    ← BitVec.toNat_inj,← BitVec.toNat_inj (x := lane (y 19) 0)]
  change ((y 28).toNat = (y 25).toNat ∧ (y 19).toNat % 256 = 0) ↔ _
  split
  · omega
  · split <;> omega

#print axioms encodings
#print axioms issued
#print axioms contents
#print axioms intact
#print axioms untouched
#print axioms readback
#print axioms comparison
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
