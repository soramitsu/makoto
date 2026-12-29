import LinkSlotMemory
open Norito.Release.LinkSlotMemory
-- At depth 64, [SP,#48..55] misses the saved LR. [SP,#56..63] overwrites it.
example : classify true false 0xf9001be8 64 = some .stackStore ∧
    classify true false 0xf9001fe8 64 = none := by decide +kernel
-- Changing X30 to X28 in the sole retirement-slot save no longer qualifies the store.
example : classify true false 0xa9037bfd 64 = some .save ∧
    classify true false 0xa90373fd 64 = none := by decide +kernel
-- ADD X29,SP,#48 establishes FP at -16. #40 does not, so the next FP-relative store is rejected.
example : nextFP 0x9100c3fd 64 false = true ∧ nextFP 0x9100a3fd 64 false = false ∧
    classify true false 0xf90003a8 64 = none := by decide +kernel
