import LoanWeightsRow17

namespace Makoto.S1.Bridge.LoanGoals.LoanWeights.Controls
open Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open Makoto.S1.CoreVC.Native NativeProof EvidenceReplay Row17
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def changed (f : Weights → Weights) :=
  scalar17.weights.set 0 (f scalar17.weights[0])

def edit (f : List (List Int) → List (List Int)) :=
  observed.set 0 (f observed[0])

def rejected (rs : Signed) (us : List Weights) :=
  (check item.1 (full item.1 rs) us compact 4096).isNone

/-- The first aggregate row is zero-weight. The fifth row participates in
the proof. Scalar columns and the intercept must be kept in exact order. -/
theorem controls :
    rejected observed (changed (·.set 0 1)) = true ∧
    rejected observed (changed (·.set 4 0)) = true ∧
    rejected observed (changed List.tail) = true ∧
    rejected observed (changed List.reverse) = true ∧
    rejected observed scalar17.weights.reverse = true ∧
    rejected observed scalar17.weights.tail = true ∧
    rejected (edit List.tail) (changed List.tail) = false ∧
    rejected (edit (fun m => m.set 0 [1,0,1,0,0])) scalar17.weights = true ∧
    rejected (edit (fun m => m.set 0 [0,1,0,0,0])) scalar17.weights = true ∧
    rejected (edit (fun m => m.set 1 [254,-1,0,0,0])) scalar17.weights = true ∧
    rejected (edit (fun m => m.set 1 [255,-1,0,0,0,0])) scalar17.weights = true ∧
    rejected (edit (fun m => m.set 4 [0,1,0,-1,0])) scalar17.weights = true ∧
    rejected (edit List.reverse) (changed List.reverse) = true := by
  decide +kernel

end Makoto.S1.Bridge.LoanGoals.LoanWeights.Controls
