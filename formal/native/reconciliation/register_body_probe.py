"""Optional direct calls to the generated C helpers in the existing EL0 adapter."""
import json
from pathlib import Path
import subprocess

if __package__:
    from . import vector_sail
else:
    import vector_sail

PROBE = r'''
#define main adapter_main
#include "vector_sail.c"
#undef main

extern int64_t zMAX_VL, zCurrentVL_read(unit);
extern bool zIsSVEEnabled(uint64_t), zHaveSME(unit), zHaveSVE(unit);
extern sbits zX_read(sail_int, int64_t);
extern unit zX_set(sail_int, int64_t, sbits), zV_set(sail_int, int64_t, lbits);
extern void zV_read(lbits *, sail_int, int64_t);
extern void zVpart_read(lbits *, sail_int, sail_int, sail_int);

static uint64_t low64(uint64_t x, int w) {
    return w == 64 ? x : x & ((UINT64_C(1) << w) - 1);
}

int main(void) {
    _Static_assert(GMP_NUMB_BITS == 64, "64-bit GMP required");
    boot();
    int64_t vl = zCurrentVL_read(UNIT);
    bool enabled = zIsSVEEnabled(zPSTATE.zEL);
    int64_t active = enabled ? vl : 128;
    require_ok(zMAX_VL == 2048 && 128 <= active && active <= 2048 &&
               !zPSTATE.zEL && !zPSTATE.zSM && !have_exception, "boot context");
    const int widths[] = {8,16,32,64,128};
    const uint64_t input = UINT64_C(0xfedcba98deadbeef);
    const uint64_t upper = UINT64_C(0x0123456789abcdef);
    uint64_t before[31];
    uint64_t sp = zSP_EL0;
    for (int i = 0; i < 31; ++i) before[i] = *gprs[i] = input - i;
    sail_int n, p, w;
    mpz_inits(n,p,w,NULL);
    lbits result, value;
    CREATE(lbits)(&result);
    CREATE(lbits)(&value);
    unsigned xr=0, xw=0, vr=0, vp=0, vw=0;
    for (int i = 0; i < 32; ++i) {
        mpz_set_ui(n,i);
        require_ok(z_Z.data[i].len == 2048, "wrong physical Z length");
        const uint64_t pair[2] = { input - i, upper + i };
        mpz_import(*z_Z.data[i].bits, 2, -1, 8, 0, 0, pair);
        for (int j = 0; j < 5; ++j) {
            int width = widths[j];
            mpz_set_ui(w,width);
            if (width <= 64) {
                sbits x = zX_read(n,width);
                require_ok(x.len == width && x.bits == low64(i == 31 ? 0 : before[i],width), "X_read");
                ++xr;
            }
            zV_read(&result,n,width);
            mpz_fdiv_r_2exp(*value.bits,*z_Z.data[i].bits,width);
            require_ok(result.len == width && !mpz_cmp(*value.bits,*result.bits), "V_read");
            ++vr;
            for (int part = 0; part <= 1; ++part) {
                if (width == 128 || (part && width < 32)) continue;
                mpz_set_ui(p,part);
                zVpart_read(&result,n,p,w);
                mpz_fdiv_q_2exp(*value.bits,*z_Z.data[i].bits,part * width);
                mpz_fdiv_r_2exp(*value.bits,*value.bits,width);
                require_ok(result.len == width && !mpz_cmp(*value.bits,*result.bits), "Vpart_read");
                ++vp;
            }
        }
        for (int j = 0; j < 5; ++j) {
            int width = widths[j];
            if (width == 32 || width == 64) {
                sbits x = {.len=width, .bits=low64(input + 72 + i,width)};
                zX_set(n,width,x);
                if (i < 31) before[i] = x.bits;
                for (int k=0; k<31; ++k) require_ok(*gprs[k] == before[k], "X_set");
                require_ok(zSP_EL0 == sp && zX_read(n,64).bits == (i == 31 ? 0 : x.bits), "X readback");
                ++xw;
            }
            value.len = width;
            mpz_import(*value.bits, 2, -1, 8, 0, 0, pair);
            mpz_fdiv_r_2exp(*value.bits,*value.bits,width);
            zV_set(n,width,value);
            require_ok(z_Z.data[i].len == 2048 && !mpz_cmp(*value.bits,*z_Z.data[i].bits), "V_set");
            ++vw;
        }
    }
    /* Deliberately outside the two-limb import invariant. */
    mpz_set_ui(n,0);
    mpz_set_ui(*z_Z.data[0].bits,0);
    mpz_setbit(*z_Z.data[0].bits,128);
    value.len = 128;
    mpz_set_ui(*value.bits,0);
    zV_set(n,128,value);
    int bit = mpz_tstbit(*z_Z.data[0].bits,128);
    require_ok(bit == (active == 128) && !have_exception, "synthetic upper bit");
    printf("{\"max_vl\":%lld,\"current_vl\":%lld,\"enabled\":%d,\"sve\":%d,\"sme\":%d,"
           "\"X_read\":%u,\"X_set\":%u,\"V_read\":%u,\"Vpart_read\":%u,\"V_set\":%u,"
           "\"synthetic_bit128\":%d}\n", (long long)zMAX_VL,(long long)vl,enabled,zHaveSVE(UNIT),
           zHaveSME(UNIT),xr,xw,vr,vp,vw,bit);
    KILL(lbits)(&result);
    KILL(lbits)(&value);
    mpz_clears(n,p,w,NULL);
    model_fini();
    return 0;
}
'''


def link(work, gmp):
    (work/"probe.c").write_text(PROBE)
    subprocess.run(["clang", "-I", str(gmp/"include"), "-DHAVE_SETCONFIG", "-O2",
                    "-o", "probe", "probe.c", "armv9.o", *(k for k in vector_sail.LIB if k.endswith(".c")),
                    "-L", str(gmp/"lib"), "-lgmp", "-lz"], cwd=work, check=True)
    return json.loads(subprocess.check_output([work.resolve()/"probe"], cwd=work, text=True))


def probe(snapshot, runtime, gmp, work):
    work.mkdir()
    vector_sail.prepare(snapshot, runtime, work)
    gmp = Path(gmp).resolve(strict=True)
    subprocess.run(["clang", "-I", str(gmp/"include"), "-DHAVE_SETCONFIG", "-O0",
                    "-w", "-Dmain=armv9main", "-c", "armv9.c"], cwd=work, check=True)
    return link(work, gmp)
