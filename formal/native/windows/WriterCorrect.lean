import Interfaces
import WriterContracts

namespace Windows.Writer

-- The function numbers are checked against names, signatures, typed
-- contract expressions and definitions in the same canonical program.
def publicContract (s : Sealed.Suite) (p : Program) : Prop :=
  match s with
  | .mask => MaskContract p 7
  | .codec => CodecContract p 8 9 10
  | .divrem => DivremContract p 9 10
  | .fill => FillContract p 9
  | .search => SearchContract p 10
  | .transfer => TransferContract p 9
  | .ledger => LedgerContract p 8
  | _ => False

abbrev Correct := Sealed.Checked decode publicContract

end Windows.Writer
