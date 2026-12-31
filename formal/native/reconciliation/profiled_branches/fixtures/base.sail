// Synthetic branch declarations for the source reader.
function BRBEBranch (br_type, cond, target_address) = {
}
function SPEBranch (target, branch_type, conditional, taken_flag) = {
}
function SPEBranch__1 (target, branch_type, conditional, taken_flag, is_isb) = {
}
function BranchRecordAllowed el = {
    match el { _ => false }
}
function ProfilingBufferEnabled () = {
}
function StatisticalProfilingEnabled__1 el = {
    let tge_set : bool = false
}
function StatisticalProfilingEnabled () = {
}
bitfield BRBFCR_EL1_Type : bits(64) = { PAUSED : 3..2 }
bitfield MDCR_EL3_Type : bits(64) = { SBRBE : 4..3 }
bitfield PMBLIMITR_EL1_Type : bits(64) = { E : 5..4 }
bitfield PMSIDR_EL1_Type : bits(64) = { PBT : 6..5 }
