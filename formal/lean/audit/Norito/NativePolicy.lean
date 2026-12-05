import audit.Norito.Crc16Fold
import audit.Norito.Crc16Machine
import audit.Norito.ProofPolicy

open Norito.Crc16
run_cmd checkProofPolicy [``tableByte_correct, ``tableFour_correct, ``sliced_correct, ``Fold.hardware_correct,
  ``Machine.groups_ok, ``Machine.scalar_ok, ``Machine.long_first, ``Machine.prefix_ok]
