import Utf8Pack
import audit.Norito.Utf8Machine
set_option linter.unusedSimpArgs false
namespace Norito.Release.Utf8Scan
open Makoto.Utf8 Norito.Utf8Machine Norito.Release.Utf8Pack MakotoPkg.m_simdutf8

def digit (w : W) (i : Nat) : B := (w >>> (8*i)).setWidth 8
def history (w : W) : History := ⟨(digit w 7).toNat,(digit w 6).toNat,(digit w 5).toNat⟩
def lanes (w : W) : List (Fin 256) := (List.range 8).map fun i => (digit w i).toFin

private theorem digitZero (w : W) (b : B) : digit (push w b) 0 = b := by
  ext k hk
  simp [digit,push,BitVec.getElem_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,hk,show ¬ k ≥ 8 by omega]

private theorem digitSucc (w : W) (b : B) (i : Nat) (bound : i+1 < 8) :
    digit (push w b) (i+1) = digit w i := by
  ext k hk
  simp only [digit,push,BitVec.getElem_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
  simp [show ¬ 8*(i+1)+k < 8 by omega,show 8 ≤ 8*(i+1)+k by omega,
    show 8*(i+1)+k-8 = 8*i+k by omega,show 8*(i+1)+k<64 by omega,show 8*i+k<64 by omega]

private theorem packedDigit (xs : List B) (p n i : Nat) (bound : i<8) :
    digit (pack xs p n) i = if i < n then read xs (p+i) else 0 := by
  induction n generalizing p i with
  | zero => simp [pack,digit]
  | succ n ih =>
    rw [pack]
    cases i with
    | zero => simp [digitZero]
    | succ i =>
      rw [digitSucc _ _ _ (by omega),ih _ _ (by omega)]
      simp [Nat.add_assoc,Nat.add_comm 1 i]

theorem packedLanes (xs : List B) (p n : Nat) (bound : n ≤ 8) :
    lanes (pack xs p n) = span xs p n ++ List.replicate (8-n) 0 := by
  apply List.ext_getElem
  · simp [lanes,span];omega
  · intro i lo hi
    have limit : i<8 := by simpa [lanes] using lo
    simp only [lanes,List.getElem_map,List.getElem_range,packedDigit _ _ _ _ limit]
    by_cases atData : i<n
    · rw [List.getElem_append_left (by simpa [span] using atData)]
      simp [span,atData]
    · rw [List.getElem_append_right (by simp [span];omega)]
      simp [atData]

theorem foldHistory (h : History) (w : W) :
    (lanes w).foldl (fun s (b : Fin 256) => s.push b.val) h = history w := by rfl

theorem lastLegal (h : History) (w : W) (good : steps lane h (lanes w)) :
    (w >>> 56).toNat ≤ 244 := by
  have last : (digit w 7).toNat ≤ 244 := good.2.2.2.2.2.2.2.1.2.1
  have small : (w >>> 56).toNat < 256 := BitVec.toNat_ushiftRight_lt w 56 (by decide)
  change ((w >>> 56).setWidth 8).toNat ≤ 244 at last
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small] at last
  exact last

theorem laneStable (h : History) (_ : h.one<256) (ok : lane h 0) : lane (h.push 0) 0 := by
  simp [lane,restricted,needed,History.push] at *;omega

end Norito.Release.Utf8Scan
