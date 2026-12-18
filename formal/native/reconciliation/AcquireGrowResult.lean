import AcquireGrow
import AcquireSlots

/-!
Result record of finish_grow after the fresh malloc call. The pointer
or error alignment is stored first, then the byte count indexed by
X9 and finally the tag. The two paths have the same 24-byte footprint.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1400000
set_option format.width 200

def publish (m : Memory) (p : Word) (r : Word × Word × Word) : Memory :=
  store (store (store m p 8 r.2.1) p 16 r.2.2) p 0 r.1

def decode (m : Memory) (p : Word) : Option (Word × Word × Word) := do
  let tag ← read64 m (offset p 0)
  let data ← read64 m (offset p 8)
  let bytes ← read64 m (offset p 16)
  return (tag,data,bytes)

-- Decode the actual STR-immediate fields with X19 as output base.
private def direct (m : Memory) (p : Word) (w r : Nat) (x : Word) : Option Memory :=
  let k := w / 1024 % 4096
  if w = 0xf9000000 + k*1024 + 19*32 + r then some (store m p (k*8) x)
  else none

/-- Project words 71 to 79 on return from malloc. X19 is p and X0
is ptr. Only the failure path reads the alignment saved in X21. -/
def returnedWords (m : Memory) (p ptr x20 x21 : Word) : List Nat → Option Memory
  | [a,b,c,d,e,f,g,h,i] => do
    let x9 := g / 32 % 65536
    if a != 0xb4000000 + 4*32 || b != 0xd2800000 + 8 || d != 0x14000000 + 3 ||
        f != 0x52800000 + 32 + 8 || g != 0x52800000 + x9*32 + 9 ||
        h != 0xf8206800 + 9*65536 + 19*32 + 20 then none
    else
      let first ← if ptr = 0 then direct m p e 21 x21 else direct m p c 0 ptr
      let x8 := if ptr = 0 then (1 : Word) else 0
      direct (store first p x9 x20) p i 8 x8
  | _ => none

theorem emitted (m : Memory) (p ptr bytes align : Word) :
    returnedWords m p ptr bytes align ((finishWords.drop 71).take 9) =
      some (publish m p (if ptr = 0 then (1,align,bytes) else (0,ptr,bytes))) := by
  have selected : (finishWords.drop 71).take 9 =
      [0xb4000080,0xd2800008,0xf9000660,0x14000003,0xf9000675,
       0x52800028,0x52800209,0xf8296a74,0xf9000268] := by decide +kernel
  rw [selected,returnedWords]
  by_cases null : ptr = 0
  · simp only [if_pos null]
    rfl
  · simp only [if_neg null]
    rfl

variable {p q : Word}

private theorem kept {d k : Nat} {m : Memory} {x : Word}
    (h : Has m p d x) (fit : p.toNat + 24 ≤ 2^64)
    (hd : d + 8 ≤ 24) (hk : k + 8 ≤ 24) (apart : d + 8 ≤ k ∨ k + 8 ≤ d) (y : Word) :
    Has (store m p k y) p d x := by
  intro j hj
  exact (miss (by omega) m y (by rw [addr (by omega)]; omega)).trans (h j hj)

theorem readback (fit : p.toNat + 24 ≤ 2^64) (m : Memory) (r : Word × Word × Word) :
    decode (publish m p r) p = some r := by
  have tag : Has (publish m p r) p 0 r.1 := written (by omega) _ _
  have data : Has (publish m p r) p 8 r.2.1 := by
    apply kept _ fit (by decide) (by decide) (by decide)
    apply kept _ fit (by decide) (by decide) (by decide)
    exact written (by omega) _ _
  have bytes : Has (publish m p r) p 16 r.2.2 :=
    kept (written (by omega) _ _) fit (by decide) (by decide) (by decide) _
  rw [decode,tag.load,data.load,bytes.load]
  rfl

theorem spared (fit : p.toNat + 24 ≤ 2^64) (m : Memory) (r : Word × Word × Word)
    (away : q.toNat < p.toNat ∨ p.toNat + 24 ≤ q.toNat) : publish m p r q = m q := by
  rw [publish,miss (by omega) _ _ (by omega),miss (by omega) _ _ (by omega),
    miss (by omega) _ _ (by omega)]

#print axioms emitted
#print axioms readback
#print axioms spared
end NiuePay.A64.Deferred.Capture.Projection.Acquire
