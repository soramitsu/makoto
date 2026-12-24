import LoanWeightsRow17
import LoanWeightsRow18
import LoanWeightsRow19
import LoanWeightsRow20
import LoanWeightsRow21
import LoanWeightsRow22
import LoanWeightsRow23
import LoanWeightsRow24

namespace Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open Makoto.S1.CoreVC.Native Makoto.S1.CoreVC.Native.Example
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

/-- No permutations, missing branches or duplicate witnesses supplied by
a proof search. Check each expanded statement against its own file. -/
inductive Verified (k : DirectAffineGoal.Kernel) :
    List Bytes → List Cert → List (Expanded × List Nat) → Prop where
  | nil : Verified k [] [] []
  | cons {c : Cert} {raw rs cs s b files certs bs}
      (h : Witness k c.toExpected raw c.weights rs cs s b)
      (tail : Verified k files certs bs) :
      Verified k (raw::files) (c::certs) (b::bs)

theorem Verified.sound {k : DirectAffineGoal.Kernel} {fs cs bs} (h : Verified k fs cs bs) :
    ∀ item ∈ bs, Valid item.1 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro item mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact h.valid
    · exact ih item later

theorem suffix : Verified kernel (evidence.drop 16) (certificates.drop 16) combined :=
  .cons Row17.checked <| .cons Row18.checked <| .cons Row19.checked <| .cons Row20.checked <|
  .cons Row21.checked <| .cons Row22.checked <| .cons Row23.checked <| .cons Row24.checked .nil

theorem arithmetic : ∀ item ∈ combined, Valid item.1 := suffix.sound

end Makoto.S1.Bridge.LoanGoals.LoanWeights
