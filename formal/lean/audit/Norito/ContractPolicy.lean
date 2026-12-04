import audit.Norito.Crc16Contract
import audit.Norito.ProofPolicy

open Norito.Crc16.Contract
run_cmd Norito.Crc16.checkProofPolicy [``checksum_correct, ``literal_checksum, ``portable_contract, ``hardware_contract]
