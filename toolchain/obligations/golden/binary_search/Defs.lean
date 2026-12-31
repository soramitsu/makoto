import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

def m_main.sf_sorted (x0_a : List Int) : Prop :=
  ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) → (∀ b1_j : Int, ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j)))

end
end MakotoPkg
