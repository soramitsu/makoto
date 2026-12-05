import Lean
import MakotoPkg.Defs
import audit.NativeProof.GroundValues

open MakotoPkg
open Makoto.Seq
open NativeProof.GroundValues

namespace NativeProof.GeneratedGround

private theorem crcEmpty : m_literal.sf_crc []=65535 := by
  rw [m_literal.sf_crc.eq_1,dif_pos ((element_domain [] 0 255).mp (by decide)),dif_pos (by decide)]

private theorem little (s : List Int) (i n : Int)
    (domain : s.all (fun v => decide (0≤v ∧ v≤255)))
    (inside : (0≤i ∧ 0≤n) ∧ i+n≤len s) :
    m_payload.sf_le_value s i n =
      (if n=0 then 0 else get s i+256*m_payload.sf_le_value s (i+1) (n-1)) := by
  rw [m_payload.sf_le_value.eq_1,dif_pos ⟨(element_domain s 0 255).mp domain,inside⟩]
  rfl

private theorem littleOne : m_payload.sf_le_value [1,0] 0 2=1 := by
  rw [little _ 0 2 (by decide) (by decide),if_neg (by decide),little _ (0+1) (2-1) (by decide) (by decide),
      if_neg (by decide),little _ ((0+1)+1) ((2-1)-1) (by decide) (by decide),if_pos (by decide)]
  decide

private theorem littleZero : m_payload.sf_le_value [0,0] 0 2=0 := by
  rw [little _ 0 2 (by decide) (by decide),if_neg (by decide),little _ (0+1) (2-1) (by decide) (by decide),
      if_neg (by decide),little _ ((0+1)+1) ((2-1)-1) (by decide) (by decide),if_pos (by decide)]
  decide

private theorem utfTail : m_simdutf8.sf_walk [195,169] 2 2 := by
  rw [m_simdutf8.sf_walk.eq_1,dif_pos ⟨(element_domain [195,169] 0 255).mp (by decide),by decide⟩,
      dif_pos (by decide)]
  trivial

private theorem utfPair : m_simdutf8.sf_walk [195,169] 0 2 := by
  rw [m_simdutf8.sf_walk.eq_1,dif_pos ⟨(element_domain [195,169] 0 255).mp (by decide),by decide⟩]
  simp +decide [m_simdutf8.sf_trailing,m_simdutf8.sf_second_ok,Makoto.Seq.get,utfTail]
  intro i lo hi
  have eqn : i=1 := by omega
  subst i
  decide
