#!/usr/bin/env python3
"""Replay finite scalar helper trials in the complete repaired Arm object."""
from collections import Counter
import json
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

import feature_bank as bank
import feature_trials as driver
import operand_proofs as proof
import scalar_guards as guards
from open_operands import abi, base, check, read

REPORT = "3e7278f6eaed264bd18b5cbaa639b66d1423dfaefac7a92fe7fab1668dc48b91"
digest = guards.digest
ISA = """function CurrentInstrSet () = {
    result : InstrSet = undefined;
    if UsingAArch32() then {
        result = if PSTATE.T == 0b0 then InstrSet_A32 else InstrSet_T32
    } else {
        result = InstrSet_A64
    };
    return(result)
}"""
SELECT = """enum zInstrSet zCurrentInstrSet(unit zgsz31) {
  __label__ cleanup_1,end_cleanup_1,end_function_1,end_block_exception_1;
  enum zInstrSet zcbz31; zcbz31 = zundefined_InstrSet(UNIT);
  {
    bool zgaz31; zgaz31=zUsingAArch32(UNIT);
    unit zgsz32;
    if (zgaz31) {
      bool zgaz32; {
        uint64_t zgaz33; zgaz33=zPSTATE.zT;
        zgaz32=(zgaz33 == UINT64_C(0b0));
      }
      if (zgaz32) { zcbz31=zInstrSet_A32; } else { zcbz31=zInstrSet_T32; }
      zgsz32=UNIT;
    } else { zcbz31=zInstrSet_A64; zgsz32=UNIT; }
  }
  goto cleanup_1; goto end_cleanup_1;
  cleanup_1:; goto end_function_1; end_cleanup_1:;
  end_function_1:; return zcbz31;
  end_block_exception_1:; return zInstrSet_A32;
}"""
LAYOUT = """struct zz5vecz8z5boolz9 {
  size_t len;
  bool *data;
};
typedef struct zz5vecz8z5boolz9 zz5vecz8z5boolz9;"""
DRIVER = r"""
static void record(int64_t value) {
    if (have_exception || fwrite(&value, sizeof value, 1, stdout) != 1) exit(20);
}

int main(void) {
    model_init();
    if (z__InitSystem(UNIT) != UNIT || have_exception) return 21;
    lbits arg;
    sail_int result;
    CREATE(lbits)(&arg);
    CREATE(sail_int)(&result);
    for (int n=3; n<=5; ++n) {
        for (uint64_t x=0; x<(UINT64_C(1)<<n); ++x) {
            CONVERT_OF(lbits,fbits)(&arg,x,n,true);
            zHighestSetBit(&result,arg);
            record(CONVERT_OF(mach_int,sail_int)(result));
            zLowestSetBit(&result,arg);
            record(CONVERT_OF(mach_int,sail_int)(result));
        }
    }
    KILL(lbits)(&arg);
    KILL(sail_int)(&result);
    record(zundefined_MemOp(UNIT));
    if (zFeatureImpl.len!=259 || !zFeatureImpl.data) return 22;
    for (int mask=0; mask<16; ++mask) {
        for (int i=0; i<4; ++i) zFeatureImpl.data[4+i] = (mask >> i) & 1;
        for (int a=0; a<2; ++a) {
            if (!mask && !a) continue;
            zPSTATE.znRW = a;
            for (int thumb=0; thumb<2; ++thumb) {
                zPSTATE.zT = thumb;
                for (int it=0; it<256; ++it) {
                    zPSTATE.zIT = it;
                    record(zCurrentInstrSet(UNIT));
                    record(zInITBlock(UNIT));
                    if (zPSTATE.zIT != it || zPSTATE.zT != thumb ||
                        zPSTATE.znRW != a) return 23;
                }
            }
        }
        for (int i=0; i<4; ++i)
            if (zFeatureImpl.data[4+i] != ((mask >> i) & 1)) return 24;
    }
    model_fini();
    return fflush(stdout) != 0;
}
"""


def harness(packet,arm,root):
    tree = packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    text = "\n".join(read(tree/name,12<<20,pin).decode() for name,pin in pins)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    check(abi.dec.MODEL == driver.MODEL,"object model mismatch")
    spans = abi.census.index(model)
    ids = guards.helpers(text,model,spans)
    state, = re.findall(r"^struct ProcState = \{(.*?)^}",text,re.M|re.S)
    check(all(f"\n  {k} : bits({w})," in state for k,w in (("nRW",1),("T",1),("IT",8))),
          "PSTATE field widths")
    check(text.count(ISA) == 1 and
          "enum InstrSet = {InstrSet_A64, InstrSet_A32, InstrSet_T32}" in text and
          "function HaveAArch32() = true\n" in text and
          "let aarch32 : bool = PSTATE.nRW == 0b1;" in text,"instruction set rules")
    body = model[spans["zCurrentInstrSet"]]
    abi.census.correspond(SELECT.encode(),body)
    ids["zCurrentInstrSet"] = digest(body)
    features = json.loads(read(root/"feature-bank/report.json",1<<20,bank.PIN))
    check(features["model"] == abi.dec.MODEL and
          features["features"][4:8] == ["FEAT_AA64EL"+str(i) for i in range(4)] and
          digest(model[spans["zIsFeatureImplemented"]]) == features["fragments"]["zIsFeatureImplemented"],
          "feature inputs")
    declarations = [
        LAYOUT, "enum zInstrSet { zInstrSet_A64, zInstrSet_A32, zInstrSet_T32 };",
        "enum zMemOp { zMemOp_LOAD, zMemOp_STORE, zMemOp_PREFETCH };",
        "void zHighestSetBit(sail_int *rop, lbits);", "void zLowestSetBit(sail_int *rop, lbits);",
        "enum zMemOp zundefined_MemOp(unit);", "enum zInstrSet zCurrentInstrSet(unit);",
        "bool zInITBlock(unit);"]
    for s in [*declarations,"zz5vecz8z5boolz9 zFeatureImpl;"]:
        check(("\n"+s+"\n").encode() in model,"missing ABI "+s)
    source = ['#include "sail.h"','#include <stdio.h>','#include <stdlib.h>',
              driver.reset.abi(model),*declarations,"extern zz5vecz8z5boolz9 zFeatureImpl;",DRIVER]
    return "\n".join(source).encode(),ids


def answers():
    scans = []
    for n in (3,4,5):
        for x in range(2**n):
            ones = [j for j in range(n) if x // 2**j % 2]
            scans.append([n,x,max(ones,default=-1),min(ones,default=n)])
    # The C default is MemOp_LOAD, the first Sail constructor.
    words = [k for _,_,hi,lo in scans for k in (hi,lo)]+[0]
    runs = []
    counts = Counter()
    for mask in range(16):
        for a in (False,True):
            if not (mask or a):
                continue
            for thumb in (False,True):
                isa = (2 if thumb else 1) if a else 0
                runs.append([mask,a,thumb,isa])
                counts[("A64","A32","T32")[isa]] += 256
                for it in range(256):
                    words.extend([isa,int(isa == 2 and it%16 != 0)])
    check(len(scans) == 56 and len(runs) == 62 and len(words) == 31857 and
          counts == dict(A64=7680,A32=4096,T32=4096),"incomplete domain")
    return struct.pack("<"+"q"*len(words),*words),scans,runs,counts


def modules(scans,runs):
    def rows(records):
        def arg(x):
            return str(x).lower()
        return ",\n".join("  ⟨"+",".join(map(arg,r))+"⟩" for r in records)
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in
             ("ExecutionOperands","ScalarValues","ScalarWords","ScalarScan")}
    files["ScalarTrialAnswers"] = """import ScalarScan
namespace NiuePay.ScalarTrials
open Scalar
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

structure Row where
  width : Nat
  value : Nat
  high : Int
  low : Int

def scans : List Row := [
"""+rows(scans)+"""]

def matchesScan (r : Row) : Bool :=
  let w := r.width
  let v := r.value
  let x := BitVec.ofNat w v
  v < 2^w && (findSet false x).getD w == r.low &&
    ((findSet true x).map Int.ofNat).getD (-1) == r.high &&
    scan true w v 0 (w+1) == some r.low &&
    scan false w v ((w : Int)-1) (w+1) == some r.high

theorem answers : scans.length = 56 ∧ scans.all matchesScan = true := by decide

structure Mode where
  mask : Nat
  aarch32 : Bool
  thumb : Bool
  isa : Nat

def modes : List Mode := [
"""+rows(runs)+"""]

def matchesMode (r : Mode) : Bool :=
  (r.mask != 0 || r.aarch32) &&
   (r.isa == (if r.aarch32 then (if r.thumb then 2 else 1) else 0)) &&
   ((r.isa == 2) == (r.aarch32 && r.thumb))

theorem routes : modes.length = 62 ∧ modes.all matchesMode = true := by decide

theorem reply (e : Inputs) :
    (inIT e).src = (e.t32 && (e.it.toNat % 16 != 0)) ∧
    (inIT e).dst = some (e.t32 && (e.it.toNat % 16 != 0)) := by
  rw [(inIT e).agreement]
  have h : (inIT e).src = (e.t32 && (e.it.toNat % 16 != 0)) := by
    change (e.t32 && (decide ((BitVec.ofNat 4 (e.it.toNat / 2^0)).toNat = 0) == false)) = _
    simp
    apply congrArg (fun b => e.t32 && b)
    exact Bool.eq_iff_iff.mpr (by simp)
  exact ⟨h,congrArg some h⟩

#print axioms answers
#print axioms routes
#print axioms reply
end NiuePay.ScalarTrials
"""
    return files


def replay(files,lean):
    with TemporaryDirectory() as tmp:
        logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",lean.resolve(),1)
    checked = proof.validate(files,logs)
    check(checked == 61,"proof dependencies")
    print("Lean and leanchecker verified",checked,"declarations.")


def compare(actual,expected):
    check(len(actual) == len(expected),"wrong trial size")
    if actual != expected:
        index = next(i for i,(a,b) in enumerate(zip(actual,expected,strict=True)) if a != b)
        raise ValueError("changed scalar observation "+str(index//8))


def controls(expected):
    indices = {"highest zero":0,"lowest zero":1,"highest 3":14,"lowest 3":15,
               "highest 4":46,"lowest 4":47,"highest 5":110,"lowest 5":111,
               "memory choice":112,"A32":113,"T32":113+512,
               "IT high nibble":114+512+32,"IT low nibble":114+512+2,
               "A64":113+1024,"last IT":31856}
    changes = {}
    for label,i in indices.items():
        v = bytearray(expected)
        v[8*i] ^= 1
        try:
            compare(v,expected)
        except ValueError as e:
            check(str(e) == "changed scalar observation "+str(i),"wrong changed observation")
            changes[label] = i
            continue
        raise ValueError("accepted changed "+label)
    for changed in [expected[:-1],expected+b"\x00"]:
        try:
            compare(changed,expected)
        except ValueError as e:
            check(str(e) == "wrong trial size","wrong size failure")
            continue
        raise ValueError("accepted wrong byte count")
    return changes


def main():
    p = proof.parser(__doc__)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp):
        p.error("fresh trials require --object and --gmp")
    source,ids = harness(a.packet,a.arm,a.root)
    expected,scans,runs,counts = answers()
    files = modules(scans,runs)
    changed = controls(expected)
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        driver.gen.stage_library(a.packet/"inputs/releases/sail-0.19.tbz",lib)
        for name,pin in driver.reset.NEW_RUNTIME.items():
            driver.reset.checked(lib/name,pin)
    if a.archive:
        archived = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        raw = read(a.archive/"observed.bin",1<<20)
        program = archived["executable"]
    else:
        raw,program = driver.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),source,b"")
    compare(raw,expected)
    if a.lean_bin:
        replay(files,a.lean_bin)
    data = {"scalar.c":source,"observed.bin":raw,"scans.json":proof.serialized(scans),
            "routes.json":proof.serialized(runs)}
    data.update({k+".lean":v.encode() for k,v in files.items()})
    summary = dict(model=abi.dec.MODEL,object=driver.OBJECT,features=bank.PIN,
                   runtime=driver.reset.NEW_RUNTIME,executable=program,bodies=ids,
                   observations=len(raw)//8,scans=len(scans)*2,instructions=counts,
                   states=sum(counts.values()),positive_it=16*240,memop="MemOp_LOAD",
                   controls=dict(changed=changed,malformed_size=2,body_edits=4),
                   files={k:digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(summary)
    sha = digest(data["report.json"])
    check(sha == REPORT,"changed scalar trials "+sha)
    if a.archive:
        check({f.name for f in a.archive.iterdir()} == data.keys(),"different trial inventory")
        for k,v in data.items():
            check(read(a.archive/k,1<<20) == v,"changed trial file "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 112 scans, 15872 instruction and IT replies each, one MemOp choice"
          " and 21 negative controls.",sha)


if __name__ == "__main__":
    main()
