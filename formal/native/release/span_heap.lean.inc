import Utf8Complete
import Makoto.Proof.Seq

namespace Norito.Release.SpanHeap
open Makoto.Seq MakotoPkg.m_payload
abbrev Byte := BitVec 8
abbrev W := BitVec 64
abbrev Heap := Nat → Byte

def view (h : Heap) (base cap : W) := Utf8Pack.source (Utf8Complete.memory h base cap)

theorem size (h : Heap) (base cap : W) : len (view h base cap) = (cap.toNat : Int) := by
  simp [view,Utf8Pack.len,Utf8Complete.memory]

theorem observed (h : Heap) (base cap : W) (i : Nat) (room : i < cap.toNat) :
    get (view h base cap) (i : Int) = ((h (base.toNat+i)).toNat : Int) := by
  exact (Utf8Pack.atSource _ i).trans (by rw [Utf8Complete.readAt _ _ _ _ room])

def put (h : Heap) (base count : Nat) (data : Nat → Byte) (p : Nat) :=
  if base ≤ p ∧ p < base+count then data (p-base) else h p

/-- The imported memcpy reads the heap after the inlined prefix writes. -/
def write (h : Heap) (dst src w n : Nat) (digit : Nat → Byte) : Heap :=
  let pref := put h dst w digit
  put pref (dst+w) n (fun i => pref (src+i))

theorem beyond (h : Heap) (dst src w n : Nat) (digit : Nat → Byte) (i : Nat)
    (out : i < dst ∨ dst+w+n ≤ i) : write h dst src w n digit i = h i := by
  simp only [write,put,if_neg (show ¬(dst+w ≤ i ∧ i < dst+w+n) by omega),
    if_neg (show ¬(dst ≤ i ∧ i < dst+w) by omega)]

theorem headByte {j w : Nat} (lt : j < w) :
    write h dst src w n digit (dst+j) = digit j := by
  simp [write,put,lt,show ¬(dst+w ≤ dst+j) by omega]

theorem copyByte {j n : Nat} (lt : j < n) (separate : src+n ≤ dst ∨ dst+w ≤ src) :
    write h dst src w n digit (dst+w+j) = h (src+j) := by
  have safe : ¬(dst ≤ src+j ∧ src+j < dst+w) := by omega
  simp [write,put,lt,safe]

theorem preserved (h : Heap) (dst cap : W) (p w n src : Nat) (digit : Nat → Byte)
    (fits : p+w+n ≤ cap.toNat) :
    sf_wrote (view h dst cap) (view (write h (dst.toNat+p) src w n digit) dst cap) p (p+w+n : Nat) := by
  unfold sf_wrote
  rw [size,size]
  refine ⟨⟨⟨by omega,by omega,by omega⟩,rfl⟩,?_⟩
  intro i hi out
  rw [←Int.toNat_of_nonneg hi.1,observed _ _ _ _ (by omega),observed _ _ _ _ (by omega)]
  rw [beyond _ _ _ _ _ _ _ (by omega)]

theorem copied (h : Heap) (dst cap src n : W) (p w : Nat) (digit : Nat → Byte)
    (fits : p+w+n.toNat ≤ cap.toNat)
    (separate : src.toNat+n.toNat ≤ dst.toNat ∨ dst.toNat+cap.toNat ≤ src.toNat) :
    subrange (view (write h (dst.toNat+p) src.toNat w n.toNat digit) dst cap)
      (p+w : Nat) (p+w+n.toNat : Nat) = view h src n := by
  have length := len_subrange (view (write h (dst.toNat+p) src.toNat w n.toNat digit) dst cap)
    (a := ((p+w : Nat) : Int)) (b := ((p+w+n.toNat : Nat) : Int)) (by omega) (by omega) (by rw [size]; omega)
  apply Makoto.Seq.ext (by rw [length,size]; omega)
  intro i nonneg inside
  rw [length] at inside
  rw [get_subrange _ (by omega) nonneg (by omega),←Int.toNat_of_nonneg nonneg,
    ←Int.natCast_add,observed _ _ _ _ (by omega),observed _ _ _ _ (by omega)]
  rw [show dst.toNat+(p+w+i.toNat) = dst.toNat+p+w+i.toNat by omega,copyByte (by omega) (by omega)]

open Lean in
run_cmd do
  for th in [``preserved,``copied,``beyond,``headByte] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.SpanHeap
