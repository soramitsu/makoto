bitfield FPCRType : bits(64) {
  AH : 1,
  AHP : 26,
  FIZ : 0,
  FZ : 24,
  FZ16 : 19,
  }

function FPToFixed (op, fbits, is_unsigned, fpcr, rounding, M) = {
        FPProcessException(FPExc_InvalidOp, fpcr)
    let value_name : real = value_name * 2.0 ^ fbits;
    int_result : int = RoundDown(value_name);
    let error : real = value_name - Real(int_result);
      FPRounding_TIEEVEN => {
          round_up = error > 0.5 | error == 0.5 & [int_result[0]] == 0b1
      FPRounding_POSINF => {
          round_up = error != 0.0
      FPRounding_NEGINF => {
          round_up = false
      FPRounding_ZERO => {
          round_up = error != 0.0 & int_result < 0
      FPRounding_TIEAWAY => {
          round_up = error > 0.5 | error == 0.5 & int_result >= 0
        FPProcessException(FPExc_InvalidOp, fpcr)
        FPProcessException(FPExc_Inexact, fpcr)
}

function FPUnpack__1 (fpval, fpcr_in, fpexc) = {
    fpcr[AHP] = 0b0;
    (fp_type, sign, value_name) = FPUnpackBase(fpval, fpcr, fpexc);
}

function FPUnpackBase (fpval, fpcr, fpexc) = {
    let isbfloat16 : bool = false;
    (fp_type, sign, value_name) = FPUnpackBase__1(fpval, fpcr, fpexc, isbfloat16);
}

function FPUnpackBase__1 (fpval, fpcr_in, fpexc, isbfloat16) = {
        let exp16 : bits(5) = fpval[14 .. 10];
        let frac16 : bits(10) = fpval[9 .. 0];
                fptype = FPType_Zero;
                value_name = 0.0
                fptype = FPType_Denormal;
                value_name = 2.0 ^ negate(14) * (Real(UInt(frac16)) * 2.0 ^ negate(10))
                fptype = FPType_Infinity;
                value_name = 2.0 ^ 1000000
                fptype = if [frac16[9]] == 0b1 then FPType_QNaN else FPType_SNaN;
                value_name = 0.0
            fptype = FPType_Nonzero;
            value_name = 2.0 ^ (UInt(exp16) - 15) * (1.0 + Real(UInt(frac16)) * 2.0 ^ negate(10))
            sign = [fpval[15]];
            sign = [fpval[31]];
            exp32 = fpval[30 .. 23];
            frac32 = fpval[22 .. 0]
                fptype = FPType_Zero;
                value_name = 0.0
                fptype = FPType_Zero;
                value_name = 0.0;
                fptype = FPType_Denormal;
                value_name = 2.0 ^ negate(126) * (Real(UInt(frac32)) * 2.0 ^ negate(23))
                fptype = FPType_Infinity;
                value_name = 2.0 ^ 1000000
                fptype = if [frac32[22]] == 0b1 then FPType_QNaN else
                  FPType_SNaN;
                value_name = 0.0
            fptype = FPType_Nonzero;
            value_name = 2.0 ^ (UInt(exp32) - 127) * (1.0 + Real(UInt(frac32)) * 2.0 ^ negate(23))
        sign = [fpval[63]];
        let exp64 : bits(11) = fpval[62 .. 52];
        let frac64 : bits(52) = fpval[51 .. 0];
                fptype = FPType_Zero;
                value_name = 0.0
                fptype = FPType_Zero;
                value_name = 0.0;
                fptype = FPType_Denormal;
                value_name = 2.0 ^ negate(1022) * (Real(UInt(frac64)) * 2.0 ^ negate(52))
                fptype = FPType_Infinity;
                value_name = 2.0 ^ 1000000
                fptype = if [frac64[51]] == 0b1 then FPType_QNaN else
                  FPType_SNaN;
                value_name = 0.0
            fptype = FPType_Nonzero;
            value_name = 2.0 ^ (UInt(exp64) - 1023) * (1.0 + Real(UInt(frac64)) * 2.0 ^ negate(52))
        value_name = neg_real(value_name)
}

function SignedSatQ (i, N) = {
    if i > pow2(N - 1) - 1 then {
        result = pow2(N - 1) - 1;
        saturated = true
    } else if i < negate(2 ^ (N - 1)) then {
        result = negate(2 ^ (N - 1));
        saturated = true
        result = i;
        saturated = false
    return((result[N - 1 .. 0], saturated))
}

function UnsignedSatQ (i, N) = {
    if i > pow2(N) - 1 then {
        result = pow2(N) - 1;
        saturated = true
    } else if i < 0 then {
        result = 0;
        saturated = true
        result = i;
        saturated = false
    return((result[N - 1 .. 0], saturated))
}

function SatQ (i, N, is_unsigned) = {
    (result, sat) = if is_unsigned then {
        UnsignedSatQ(i, N)
        SignedSatQ(i, N)
}

function FPProcessException (except, fpcr) = {
      FPExc_InvalidOp => {
          cumul = 0
      FPExc_DivideByZero => {
          cumul = 1
      FPExc_Overflow => {
          cumul = 2
      FPExc_Underflow => {
          cumul = 3
      FPExc_Inexact => {
          cumul = 4
      FPExc_InputDenorm => {
          cumul = 7
}

function AArch64_FPTrappedException (is_ase, accumulated_exceptions) = {
        except.syndrome[23] = Bit(0b1)
    except.syndrome[10 .. 8] = __UNKNOWN_bits(3);
        (except.syndrome[7 .. 7] @ except.syndrome[4 .. 0]) = [accumulated_exceptions[7]] @ accumulated_exceptions[4 .. 0]
    let preferred_exception_return : bits(64) = ThisInstrAddr(64);
        AArch64_TakeException(PSTATE.EL, except, preferred_exception_return, vect_offset)
        AArch64_TakeException(EL2, except, preferred_exception_return, vect_offset)
        AArch64_TakeException(EL1, except, preferred_exception_return, vect_offset)
}

function ExceptionSyndrome exceptype = {

}
