import Utf8Pack
namespace Norito.Release.SpanReadSigned
def fieldPost (data : List Int) (p e first second : Int) (layout : Fin 3) (ok : Bool) : Prop :=
  if ok then (((let b1 : Int := p; (let b2 : Int := first; (let b3 : Int := second; (let b4 : Int := e; ((b1 < b2) ∧ ((b2 ≤ b3) ∧ (b3 ≤ b4))))))) ∧ (e ≤ (Makoto.Seq.len data))) ∧ (MakotoPkg.m_payload.sf_prefix data p first (decide (layout.val ≠ 0)) (second - first))) else (MakotoPkg.m_payload.sf_has_prefix data p e (decide (layout.val ≠ 0)) (18446744073709551615 : Int) true)
def bytesPost (data : List Int) (p e first second : Int) (layout : Fin 3) (ok : Bool) : Prop :=
  if ok then (((let b1 : Int := p; (let b2 : Int := first; (let b3 : Int := second; (let b4 : Int := e; ((b1 < b2) ∧ ((b2 ≤ b3) ∧ (b3 ≤ b4))))))) ∧ (e ≤ (Makoto.Seq.len data))) ∧ (MakotoPkg.m_payload.sf_prefix data p first (decide (layout.val = 2)) (second - first))) else (MakotoPkg.m_payload.sf_has_prefix data p e (decide (layout.val = 2)) (18446744073709551615 : Int) true)
def spanPost (data : List Int) (p e first second : Int) (mode : Bool) (ok : Bool) : Prop :=
  if ok then ((let b1 : Int := p; (let b2 : Int := first; (let b3 : Int := second; (let b4 : Int := e; (let b5 : Int := (Makoto.Seq.len data); ((b1 < b2) ∧ ((b2 ≤ b3) ∧ ((b3 ≤ b4) ∧ (b4 ≤ b5))))))))) ∧ (MakotoPkg.m_payload.sf_prefix data p first mode (second - first))) else (MakotoPkg.m_payload.sf_has_prefix data p e mode (18446744073709551615 : Int) true)
end Norito.Release.SpanReadSigned
