import Utf8Pack
namespace Norito.Release.LengthSigned
def lengthPost (data : List Int) (p e first second : Int) (layout : Fin 3) (ok : Bool) : Prop :=
  if ok then (((let b1 : Int := p; (let b2 : Int := second; (let b3 : Int := e; ((b1 ≤ b2) ∧ (b2 ≤ b3))))) ∧ (e ≤ (Makoto.Seq.len data))) ∧ (MakotoPkg.m_payload.sf_prefix data p second (decide (layout.val ≠ 0)) first)) else (¬ (MakotoPkg.m_payload.sf_has_prefix data p e (decide (layout.val ≠ 0)) (18446744073709551615 : Int) false))
def countPost (data : List Int) (p e first second : Int) (layout : Fin 3) (ok : Bool) : Prop :=
  if ok then (((let b1 : Int := p; (let b2 : Int := second; (let b3 : Int := e; ((b1 ≤ b2) ∧ (b2 ≤ b3))))) ∧ (e ≤ (Makoto.Seq.len data))) ∧ (MakotoPkg.m_payload.sf_prefix data p second (decide (layout.val ≠ 2)) first)) else (¬ (MakotoPkg.m_payload.sf_has_prefix data p e (decide (layout.val ≠ 2)) (18446744073709551615 : Int) false))
end Norito.Release.LengthSigned
