"""Exercise the original helper symbols in the complete repaired object."""
import re
import struct

import feature_trials as driver
from execution_helpers_paths import ENUMS, check

NAMES = ("DecodeRegShift","DecodeShift","DecodeRegExtend","FPDecodeRM","FPDecodeRounding")
TEST = r"""
static void write_word(uint64_t n) {
    if (have_exception || fwrite(&n, sizeof n, 1, stdout) != 1) exit(11);
}

int main(void) {
    model_init();
    z__InitSystem(UNIT);
    for (int i=0;i<4;i++) write_word(zDecodeRegShift(i));
    for (int i=0;i<4;i++) write_word(zDecodeShift(i));
    for (int i=0;i<8;i++) write_word(zDecodeRegExtend(i));
    for (int i=0;i<4;i++) write_word(zFPDecodeRM(i));
    for (int i=0;i<4;i++) write_word(zFPDecodeRounding(i));
    write_word(zundefined_SRType(UNIT));
    for (uint64_t i=0;i<4;i++) {
        for (int j=0;j<66;j++) {
            uint64_t mask = j == 64 ? 0 : j == 65 ? UINT64_MAX : UINT64_C(1) << j;
            zFPCR.zbits = (mask & ~(UINT64_C(3) << 22)) | (i << 22);
            write_word(zFPRoundingMode(zFPCR_read(UNIT)));
        }
    }
    lbits x;
    sail_int y;
    CREATE(lbits)(&x);
    CREATE(sail_int)(&y);
    for (int i=0;i<256;i++) {
        CONVERT_OF(lbits,fbits)(&x,i,8,true);
        for (int u=0;u<2;u++) {
            zasl_Int(&y,x,u != 0);
            write_word((uint64_t)CONVERT_OF(mach_int,sail_int)(y));
        }
    }
    KILL(sail_int)(&y);
    KILL(lbits)(&x);
    for (int c=0;c<2;c++) {
        zPSTATE.zC = c;
        for (int i=0;i<4096;i++) {
            write_word(zA32ExpandImm(i));
            write_word(zT32ExpandImm(i));
        }
    }
    for (int n=16;n<=64;n*=2) {
        for (int i=0;i<256;i++) {
            sbits v = zVFPExpandImm(i,n);
            if (v.len != n) return 12;
            write_word(v.bits);
        }
    }
    for (int a=0;a<2;a++) {
        zPSTATE.znRW = a;
        for (int op=0;op<2;op++) {
            for (int cm=0;cm<16;cm++) {
                for (int i=0;i<256;i++) {
                    uint64_t value = zAdvSIMDExpandImm(op,cm,i);
                    if (a && op && cm == 15) {
                        if (!have_exception || !current_exception ||
                            current_exception->kind != Kind_zError_ReservedEncoding) return 13;
                        have_exception = false;
                        write_word(0);
                    } else write_word(value);
                }
            }
        }
    }
    if (!zFeatureImpl.data || zFeatureImpl.len != 259) return 14;
    for (int mask=0;mask<16;mask++) {
        for (int i=0;i<4;i++) zFeatureImpl.data[4+i] = ((mask >> i) & 1) != 0;
        write_word(zHaveAArch64(UNIT));
    }
    model_fini();
    return fflush(stdout) != 0;
}
"""


def harness(model):
    prelude = driver.reset.abi(model)
    parts = ['#include "sail.h"', '#include <stdio.h>', '#include <stdlib.h>', prelude]
    e = model.index(b"\nenum kind_zexception {")
    parts.append(model[e+1:model.index(b"};",e)+2].decode())
    check(b"\nstruct zexception *current_exception = NULL;" in model,"exception state")
    for ty in ["struct zexception","struct zz5vecz8z5boolz9","struct zFPCR_Type","struct zFPCRType",*("enum z"+k for k in ENUMS)]:
        i = model.index(("\n"+ty+" {").encode())
        suffix = b"\n};" if ty in ("struct zexception","struct zz5vecz8z5boolz9") else b"};"
        parts.append(model[i+1:model.index(suffix,i)+len(suffix)].decode())
    check(b"\nstruct zFPCR_Type zFPCR;\n" in model,"missing FPCR")
    parts.append("extern struct zFPCR_Type zFPCR;")
    parts.append("extern struct zexception *current_exception;")
    parts.append("extern struct zz5vecz8z5boolz9 zFeatureImpl;")
    for key in (*NAMES,"HaveAArch64","asl_Int","A32ExpandImm","T32ExpandImm","VFPExpandImm","AdvSIMDExpandImm",
                "undefined_SRType","FPRoundingMode","FPCR_read"):
        p = model.index((" z"+key+"(").encode())
        line = model[model.rindex(b"\n",0,p)+1:model.index(b"\n",p)]
        check(re.fullmatch(rb"[\w ]+ z"+key.encode()+rb"\([^\n]*\);",line),"wrong prototype "+key)
        parts.append(line.decode())
    return ("\n".join(parts)+TEST).encode()


def render(wires,n):
    if wires == "reserved":
        return 0
    def at(x):
        return x if x in (0,1) else (n >> (abs(x)-2) & 1) ^ int(x < 0)
    return sum(at(x)<<i for i,x in enumerate(wires))


def expected(orders,enum,immediate):
    def ordinal(k,i):
        constructor = enum[k][i][0]
        return orders[constructor.split("_",1)[0]].index(constructor)
    data = [ordinal(k,i) for k in NAMES for i in range(len(enum[k]))]
    data.append(orders["SRType"].index("SRType_LSL"))
    data += [ordinal("FPDecodeRounding",i) for i in range(4) for _ in range(66)]
    data += [i if u or i<128 else i-256 for i in range(256) for u in range(2)]
    data += [render(immediate[k][i>>7][0],i) for _ in range(2)
             for i in range(4096) for k in ("A32ExpandImm","T32ExpandImm")]
    data += [render(pattern[0],i) for pattern in immediate["VFPExpandImm"] for i in range(256)]
    data += [render(pattern[0],i) for a in range(2)
             for pattern in immediate["AdvSIMDExpandImm"+str(a)] for i in range(256)]
    data += [int(mask != 0) for mask in range(16)]
    check(len(data) == 34353,"wrong number of native probes")
    return b"".join(struct.pack("<Q",n % 2**64) for n in data)
