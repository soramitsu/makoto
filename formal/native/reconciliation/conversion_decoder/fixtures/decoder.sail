
    let 'd = UInt(Rd);
    let 'n = UInt(Rn);
    let 'intsize = if sf == 0b1 then 64 else 32;
    fltsize : {16, 32, 64, 128} = 16;
    op : FPConvOp = undefined;
    rounding : FPRounding = undefined;
    is_unsigned : bool = undefined;
    part : {0, 1} = 0;
    match ftype {
      0b00 => {
          fltsize = 32
      },
      0b01 => {
          fltsize = 64
      },
      0b10 => {
          if (opcode[2 .. 1] @ rmode) != 0b1101 then {
              throw(Error_Undefined())
          };
          fltsize = 128
      },
      0b11 => {
          if HaveFP16Ext() then {
              fltsize = 16
          } else {
              throw(Error_Undefined())
          }
      }
    };
    match opcode[2 .. 1] @ rmode {
      [bitzero, bitzero, _, _] => {
          rounding = FPDecodeRounding(rmode);
          is_unsigned = [opcode[0]] == 0b1;
          op = FPConvOp_CVT_FtoI
      },
      0b0100 => {
          rounding = FPRoundingMode(FPCR_read());
          is_unsigned = [opcode[0]] == 0b1;
          op = FPConvOp_CVT_ItoF
      },
      0b1000 => {
          rounding = FPRounding_TIEAWAY;
          is_unsigned = [opcode[0]] == 0b1;
          op = FPConvOp_CVT_FtoI
      },
      0b1100 => {
          if fltsize != 16 & fltsize != intsize then {
              throw(Error_Undefined())
          };
          op = if [opcode[0]] == 0b1 then FPConvOp_MOV_ItoF else
            FPConvOp_MOV_FtoI;
          part = 0
      },
      0b1101 => {
          if intsize != 64 | fltsize != 128 then {
              throw(Error_Undefined())
          };
          op = if [opcode[0]] == 0b1 then FPConvOp_MOV_ItoF else
            FPConvOp_MOV_FtoI;
          part = 1;
          fltsize = 64
      },
      0b1111 => {
          if not_bool(HaveFJCVTZSExt()) then {
              throw(Error_Undefined())
          };
          rounding = FPRounding_ZERO;
          is_unsigned = [opcode[0]] == 0b1;
          op = FPConvOp_CVT_FtoI_JS
      },
      _ => {
          throw(Error_Undefined())
      }
    };
    let op = op;
    let 'part = part;
    let 'fltsize = fltsize;
    match fltsize {
      16 => {
          execute_aarch64_instrs_float_convert_int(d, 16, intsize, n, op, part, rounding, is_unsigned)
      },
      32 => {
          execute_aarch64_instrs_float_convert_int(d, 32, intsize, n, op, part, rounding, is_unsigned)
      },
      64 => {
          execute_aarch64_instrs_float_convert_int(d, 64, intsize, n, op, part, rounding, is_unsigned)
      },
      128 => {
          execute_aarch64_instrs_float_convert_int(d, 128, intsize, n, op, part, rounding, is_unsigned)
      },
      _ => {
          assert(false)
      }
    }
}
