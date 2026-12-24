"""Materialize a separately pinned Sail 0.19 ASR correction in a disposable link."""
import difflib
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import feature_trials as native
from open_operands import check
from operand_proofs import digest

BASE = "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52"
FIXED = "6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f"
HEADER = b"""void arith_shiftr(lbits *rop, const lbits op1, const sail_int op2)
{
  rop->len = op1.len;
  mp_bitcnt_t shift_amt = mpz_get_ui(op2);
"""
OLD = HEADER+b"""  mp_bitcnt_t sign_bit = op1.len - 1;
  mpz_fdiv_q_2exp(*rop->bits, *op1.bits, shift_amt);
  if(mpz_tstbit(*op1.bits, sign_bit) != 0) {
    /* */
    for(; shift_amt > 0; shift_amt--) {
      mpz_setbit(*rop->bits, sign_bit - shift_amt + 1);
    }
  }"""
NEW = HEADER+b"""  if (shift_amt > op1.len) shift_amt = op1.len;
  mpz_fdiv_q_2exp(*rop->bits, *op1.bits, shift_amt);
  if (op1.len > 0 && mpz_tstbit(*op1.bits, op1.len - 1) != 0) {
    for (; shift_amt > 0; shift_amt--) {
      mpz_setbit(*rop->bits, op1.len - shift_amt);
    }
  }"""


def repair(raw):
    check(raw.count(OLD)==1 and digest(raw)==native.reset.NEW_RUNTIME["sail.c"]==BASE,
          "different arithmetic shift implementation")
    result = raw.replace(OLD,NEW,1)
    check(digest(result)==FIXED,"different clamped arithmetic shift "+digest(result))
    return result


def runtime(packet):
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        native.gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        files = {k:native.reset.checked(lib/k,pin) for k,pin in native.reset.NEW_RUNTIME.items()}
    raw = files["sail.c"]
    fixed = repair(raw)
    patch = b"".join(difflib.diff_bytes(difflib.unified_diff,raw.splitlines(True),fixed.splitlines(True),
                                        fromfile=b"a/lib/sail.c",tofile=b"b/lib/sail.c"))
    return files,patch


def run(files,obj,gmp,clang,driver,inputs,repaired):
    check(native.gen.file_sha(obj)==native.OBJECT,"wrong Arm object")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        for name,data in files.items():
            if name=="sail.c" and repaired:
                data = repair(data)
            (folder/name).write_bytes(data)
        (folder/"trial.c").write_bytes(driver)
        exe = folder/"trial"
        subprocess.run([clang,"-Wl,-reproducible","-O0","-DHAVE_SETCONFIG","-I",gmp/"include",
                        "trial.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c",
                        obj.resolve(),"-L",gmp/"lib","-lgmp","-lz","-o",exe],cwd=folder,check=True)
        result = subprocess.run([exe],input=inputs,cwd=folder,timeout=120,capture_output=True,check=True)
        check(not result.stderr,"unexpected native diagnostics")
        return result.stdout,native.gen.file_sha(exe)
