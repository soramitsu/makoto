import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_main.sf_f (x0_n : Int) : Int :=
  if g0 : True then (if c1 : x0_n ≤ (0 : Int) then (0 : Int) else (let b0_unused : Int := MakotoPkg.m_main.sf_f (x0_n - (1 : Int)); b0_unused + (MakotoPkg.m_main.sf_f (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end
end MakotoPkg
