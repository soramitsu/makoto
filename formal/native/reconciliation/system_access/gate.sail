function AArch64_CheckSystemAccess (op0, op1, crn, crm, op2, rt, read) = {
    if HaveBTIExt() then {
        BranchTargetCheck()
    };
    if (HaveTME() & TSTATE.depth > 0) & not_bool(CheckTransactionalSystemAccess(op0, op1, crn, crm, op2, read)) then {
        FailTransaction(TMFailure_ERR, false)
    };
    return()
}
