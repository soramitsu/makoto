import Utf8ScanBytes
import Utf8FullWord
import Utf8BlockSource
namespace Norito.Release.Utf8Scan
open Makoto.Utf8 Norito.Utf8Machine Norito.Release.Utf8Pack MakotoPkg.m_simdutf8
def BlockLaw : Prop := ∀ w prev : W, (prev >>> 56).toNat ≤ 244 →
    (sf_block_ok (value w) (value prev) ↔ steps lane (history prev) (lanes w))

theorem scan (blocks : BlockLaw) (xs : List B) (p n : Nat) (prev : W) (fit : p+n ≤ xs.length)
    (prior : (prev >>> 56).toNat ≤ 244) :
    sf_scan (source xs) p (p+n : Nat) (value prev) ↔
    withSentinel lane (history prev) (span xs p n) := by
  classical
  induction n using Nat.strongRecOn generalizing p prev with
  | ind n ih =>
    have lo : 0 ≤ value prev := by unfold value;omega
    have hi : value prev ≤ 18446744073709551615 := by
      have v := prev.isLt;change prev.toNat < 18446744073709551616 at v;unfold value;omega
    rw [sf_scan.eq_def,dif_pos ⟨⟨bounded _,lo,hi⟩,by rw [len];omega⟩]
    by_cases tail : n<8
    · rw [dif_pos (by omega),padded _ _ _ fit,blocks _ _ prior,packedLanes _ _ _ (by omega)]
      rw [show 8-n = (7-n)+1 by omega]
      exact padded_sentinel lane laneStable _ (digit prev 7).isLt _ _
    · rw [dif_neg (by omega)]
      simp only [full]
      let w := pack xs p 8
      have f : lanes w = span xs p 8 := by simpa [w] using packedLanes xs p 8 (by decide)
      have cat : span xs p n = span xs p 8 ++ span xs (p+8) (n-8) := by
        conv => lhs; rw [show n=8+(n-8) by omega]
        rw [spanAdd]
      have splitSent (h : History) (a b : List (Fin 256)) : withSentinel lane h (a++b) ↔
          steps lane h a ∧ withSentinel lane (a.foldl (fun s x => s.push x.val) h) b := by
        induction a generalizing h with
        | nil => simp [steps]
        | cons x xs rec => simp [withSentinel,steps,rec,and_assoc]
      rw [cat,splitSent,← f,foldHistory]
      change (if _ : sf_block_ok (value w) (value prev) then _ else False) ↔ _
      by_cases good : steps lane (history prev) (lanes w)
      · rw [dif_pos ((blocks w prev prior).mpr good)]
        have eq := ih (n-8) (by omega) (p+8) w (by omega) (lastLegal _ _ good)
        rw [show ((p+8+(n-8) : Nat) : Int) = ((p+n : Nat) : Int) by omega] at eq
        simpa [good] using eq
      · simp [good,dif_neg (fun h => good ((blocks w prev prior).mp h))]
theorem signedBlocks : BlockLaw := by
  intro w prev prior
  simpa only [Norito.Release.Utf8BlockSource.lanes,Norito.Release.Utf8BlockSource.bytes,List.map_map,
    Function.comp_def,lanes] using Norito.Release.Utf8BlockSource.block w prev prior

theorem fromSource (xs : List B) (p e : Nat) (fit : p ≤ e ∧ e ≤ xs.length) :
    sf_scan (source xs) p e 0 ↔ scalar 0 128 192 ((span xs p (e-p)).map Fin.val) := by
  have same := scan signedBlocks xs p (e-p) 0 (by omega) (by decide)
  rw [show p+(e-p) = e by omega] at same
  change sf_scan (source xs) p e 0 ↔ withSentinel lane initial (span xs p (e-p)) at same
  rw [same,← padded_sentinel lane laneStable _ (by decide) _ 0,padded_core]

end Norito.Release.Utf8Scan
