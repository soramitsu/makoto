import Interfaces
import SourceContracts

namespace Windows.Source

-- Interpret the closed contract vocabulary from Interfaces.lean over
-- the public functions of any successfully decoded program.
def publicContract (s : Sealed.Suite) (p : Program) : Prop :=
  match s with
  | .octet => BoundaryCorrect p 5
  | .pair => DifferenceCorrect p 5
  | .workspace => AccumulateCorrect p 5 ∧ VisitCorrect p 6
  | _ => False

abbrev Correct := Sealed.Checked decode publicContract

end Windows.Source
