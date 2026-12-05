import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_main.sf_g (x0_n : Int) : Prop :=
  if g0 : (0 : Int) ≤ x0_n then (if c1 : x0_n > (0 : Int) then (let m0 : Int := (0 : Int); let m1 : Int := x0_n; ∃ b0_i : Int, if c2 : (m0 ≤ b0_i) ∧ (b0_i < m1) then (MakotoPkg.m_main.sf_g b0_i) else False) else False) else False
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end
end MakotoPkg
