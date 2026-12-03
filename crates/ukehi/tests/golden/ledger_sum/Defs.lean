import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_ledger.sf_sum (x0_s : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_s) = (0 : Int) then (0 : Int) else ((MakotoPkg.m_ledger.sf_sum (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) + (Makoto.Seq.get x0_s ((Makoto.Seq.len x0_s) - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_s) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end
end MakotoPkg
