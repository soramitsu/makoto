function execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd (d, datasize, elements, esize, n, rounding, is_unsigned) = {
    CheckFPAdvSIMDEnabled64();
    let operand : bits('datasize) = V_read(n, datasize);
    element : bits('esize) = undefined;
    let fpcr : FPCRType = FPCR_read();
    let merge : bool = elements == 1 & IsMerging(fpcr);
    result : bits(128) = if merge then V_read(d, 128) else Zeros(128);
    foreach (e from 0 to (elements - 1) by 1 in inc) {
        element = Elem_read(operand, e, esize);
        result = Elem_set(result, e, esize, FPToFixed(element, 0, is_unsigned, fpcr, rounding, esize))
    };
    V_set(d, 128) = result
}
function execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd (d, datasize, elements, esize, n, rounding, is_unsigned) = {
    CheckFPAdvSIMDEnabled64();
    let operand : bits('datasize) = V_read(n, datasize);
    element : bits('esize) = undefined;
    let fpcr : FPCRType = FPCR_read();
    let merge : bool = elements == 1 & IsMerging(fpcr);
    result : bits(128) = if merge then V_read(d, 128) else Zeros(128);
    foreach (e from 0 to (elements - 1) by 1 in inc) {
        element = Elem_read(operand, e, esize);
        result = Elem_set(result, e, esize, FPToFixed(element, 0, is_unsigned, fpcr, rounding, esize))
    };
    V_set(d, 128) = result
}
function execute_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd (d, datasize, elements, esize, n, is_unsigned) = {
    CheckFPAdvSIMDEnabled64();
    let operand : bits('datasize) = V_read(n, datasize);
    let fpcr : FPCRType = FPCR_read();
    let merge : bool = elements == 1 & IsMerging(fpcr);
    result : bits(128) = if merge then V_read(d, 128) else Zeros(128);
    let rounding : FPRounding = FPRoundingMode(fpcr);
    element : bits('esize) = undefined;
    foreach (e from 0 to (elements - 1) by 1 in inc) {
        element = Elem_read(operand, e, esize);
        result = Elem_set(result, e, esize, FixedToFP(element, 0, is_unsigned, fpcr, rounding, esize))
    };
    V_set(d, 128) = result
}
function prior (unit) = {
    0
}
function retry (immh) = {
    if immh == 0b0000 then {
        throw(Error_See("asimdimm"))
    }
}
