import MakotoPkg.Defs
import Makoto.Proof.Word
import Makoto.Proof.Seq
import Std.Tactic.BVDecide
set_option linter.unusedSimpArgs false
namespace Norito.Release.Utf8Pack
open MakotoPkg.m_simdutf8
abbrev W := BitVec 64
abbrev B := BitVec 8
def source (xs : List B) : List Int := xs.map fun b => (b.toNat : Int)
def read (xs : List B) (p : Nat) : B := xs.getD p 0

theorem atSource (xs : List B) (p : Nat) : Makoto.Seq.get (source xs) (p : Int) = ((read xs p).toNat : Int) := by
  by_cases hp : p < xs.length <;> simp [source,read,Makoto.Seq.get,List.getD_eq_getElem?_getD,hp]

theorem len (xs : List B) : Makoto.Seq.len (source xs) = (xs.length : Int) := by simp [source,Makoto.Seq.len]

theorem bounded (xs : List B) : ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len (source xs) →
    0 ≤ Makoto.Seq.get (source xs) i ∧ Makoto.Seq.get (source xs) i ≤ 255 := by
  intro i nonneg _
  rw [← Int.toNat_of_nonneg nonneg,atSource]
  have h : (read xs i.toNat).toNat < 256 := (read xs i.toNat).isLt
  omega

def push (tail : W) (b : B) := (tail <<< 8) ||| (b.setWidth 64)
def pack (xs : List B) (p : Nat) : Nat → W
  | 0 => 0
  | n+1 => push (pack xs (p+1) n) (read xs p)
def span (xs : List B) (p n : Nat) : List (Fin 256) :=
  (List.range n).map fun i => (read xs (p+i)).toFin

theorem spanAdd (xs : List B) (p a b : Nat) : span xs p (a+b) = span xs p a ++ span xs (p+a) b := by
  simp [span,List.range_add,List.map_map,Nat.add_assoc,Function.comp_def]
theorem spanCons (xs : List B) (p n : Nat) : span xs p (n+1) = (read xs p).toFin :: span xs (p+1) n := by
  rw [Nat.add_comm n 1,spanAdd]
  simp [span]
theorem spanLength (xs : List B) (p n : Nat) : (span xs p n).length = n := by simp [span]

def value (w : W) : Int := w.toNat

theorem joinWord (u v : W) : Makoto.bor 64 false (value u) (value v) = value (u ||| v) := by
  change Makoto.ofBits false (BitVec.ofInt 64 (Makoto.ofBits false u) ||| BitVec.ofInt 64 (Makoto.ofBits false v)) = _
  rw [Makoto.Word.ofInt_ofBits,Makoto.Word.ofInt_ofBits];rfl

theorem shiftWord (w : W) (n : Nat) :
    (value w * (2:Int)^n) % 18446744073709551616 = value (w <<< n) := by
  exact (Makoto.Word.shl_wrap w n).symm

theorem widen (b : B) : (b.toNat : Int) = value (b.setWidth 64) := by
  unfold value
  rw [BitVec.toNat_setWidth_of_le (by decide)]

private theorem joined (w : W) (b : B) : Makoto.bor 64 false ((value w*256)%18446744073709551616) b.toNat =
    value (push w b) := by
  rw [show (256:Int) = 2^8 by decide,shiftWord,widen,joinWord];rfl

theorem padded (xs : List B) (p n : Nat) (fit : p+n ≤ xs.length) :
    sf_padded (source xs) p (p+n : Nat) = value (pack xs p n) := by
  induction n generalizing p with
  | zero =>
    rw [sf_padded.eq_def,dif_pos ⟨bounded _,by rw [len];omega⟩,dif_pos (by omega)];rfl
  | succ n ih =>
    rw [sf_padded.eq_def,dif_pos ⟨bounded _,by rw [len];omega⟩,dif_neg (by omega)]
    rw [show ((p+(n+1) : Nat) : Int) = ((p+1+n : Nat) : Int) by omega,
      show (p : Int)+1 = ((p+1 : Nat) : Int) by omega,ih _ (by omega),atSource,joined];rfl

end Norito.Release.Utf8Pack
