"""Extra primitives for the exact no-fold control. Disabled on all other inputs."""
from contextlib import contextmanager
from contextvars import ContextVar
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

MODEL = "8663cfdfca7511dd98a635fe9d22a352c9ecd1a119ab4d77892419a225f39f5f"
_SCOPE = ContextVar("unfolded_arm_emulator",default=False)


def enabled():
    return _SCOPE.get()


def helpers(zeros, fp16, impl, header):
    if __package__:
        from . import regenerated_census as c
    else:
        import regenerated_census as c
    c.correspond(b"""
      void zZeros(lbits *zcbz31, sail_int zn) {
        __label__ end_function_1, end_block_exception_2, end_function_3;
        zeros((*(&zcbz31)), zn);
        end_function_1: ; goto end_function_3;
        end_block_exception_2: ; goto end_function_3;
        end_function_3: ;
      }""",zeros)
    c.correspond(b"""
      bool zHaveFP16Ext(unit zgsz31) {
        __label__ end_function_1, end_block_exception_2;
        bool zcbz31;
        zcbz31 = true;
        end_function_1: ;
        return zcbz31;
        end_block_exception_2: ;
        return false;
      }""",fp16)
    c.check(b"\n#define UNIT 0\n" in header and
            b"\nvoid undefined_int(sail_int *rop, const int n)\n{\n  mpz_set_ui(*rop, (uint64_t) n);\n}\n" in impl and
            b"\nvoid zeros(lbits *rop, const sail_int op)\n{\n  rop->len = mpz_get_ui(op);\n"
            b"  mpz_set_ui(*rop->bits, 0);\n}\n" in impl, "changed runtime constants")


@contextmanager
def control(packet,model):
    if __package__:
        from . import regenerate_sail as gen, regenerated_census as census
    else:
        import regenerate_sail as gen
        import regenerated_census as census
    census.check(sha256(model).hexdigest()==MODEL,"different control emission")
    index=census.index(model)
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        helpers(model[index["zZeros"]],model[index["zHaveFP16Ext"]],
                (lib/"sail.c").read_bytes(),(lib/"sail.h").read_bytes())
    token=_SCOPE.set(True)
    try:
        yield
    finally:
        _SCOPE.reset(token)
