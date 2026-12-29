"""Native reset-to-conversion observations for both integrated Arm objects."""
import argparse
from dataclasses import asdict
import itertools
import json
import math
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import integrated_build as build
import integrated_float as decode
import integrated_float_reference as reference
import integrated_policy as policy
import operand_proofs as proof
import thumb_reset
from execution_dimensions import check


REPORT = "c2bb72ec4572346e74f95cbdaecde21e961e91889992bc9c86c5fe28d2945df9"
STATE = struct.Struct("<111Q")
HEADER = """#include "sail.h"
#include "rts.h"
#include <stdio.h>
#include <stdlib.h>
"""

DRIVER = r"""
static void observe(void) {
    if (have_exception || !mpz_fits_ulong_p(zSEE) || z_Z.len != 32) exit(21);
    struct zProcState p = zPSTATE;
    uint64_t state[] = {
        z_PC, z__ThisInstr, mpz_get_ui(zSEE), p.zN*8 + p.zZ*4 + p.zC*2 + p.zV,
        p.zEL, p.zSP, p.znRW, zESR_EL3.zbits, zFAR_EL3, zELR_EL3,
        zSPSR_EL3.zbits, zFPCR.zbits, zFPSR.zbits, zCPTR_EL3.zbits,
        zHaveAltFP(UNIT), zHaveFJCVTZSExt(UNIT),
        REGS
    };
    uint64_t simd[64];
    for (unsigned j=0;j<32;j++) {
        lbits v=z_Z.data[j];
        if (v.len<128 || mpz_sgn(*v.bits)<0 || mpz_sizeinbase(*v.bits,2)>128) exit(22);
        simd[2*j] = mpz_getlimbn(*v.bits,0);
        simd[2*j+1] = mpz_getlimbn(*v.bits,1);
    }
    if (fwrite(state,sizeof state,1,stdout)!=1 || fwrite(simd,sizeof simd,1,stdout)!=1) exit(23);
}
int main(void) {
    _Static_assert(GMP_NUMB_BITS==64, "expected 64-bit GMP limbs");
    uint32_t n,code[512];
    if (fread(&n,4,1,stdin)!=1 || n==0 || n>512 ||
        fread(code,4,n,stdin)!=n || fgetc(stdin)!=EOF || ferror(stdin)) return 24;
    model_init();
    z__InitSystem(UNIT);
    for (unsigned i=0;i<n;i++)
        for (unsigned j=0;j<4;j++) write_mem(4*i+j,(code[i]>>(8*j))&255);
    observe();
    for (unsigned i=0;i<n;i++) { zstep_model(UNIT); observe(); }
    model_fini();
    return fflush(stdout)!=0;
}
"""


def driver(model):
    decl = ["uint64_t zR"+str(i)+";" for i in range(2,31)]
    decl += ["zz5vecz8z5bvz9 z_Z;","bool zHaveAltFP(unit);","bool zHaveFJCVTZSExt(unit);"]
    layout = ["struct zz5vecz8z5bvz9 {\n  size_t len;\n  lbits *data;\n};\n"
              "typedef struct zz5vecz8z5bvz9 zz5vecz8z5bvz9;"]
    for name in ("FPCR","FPSR","CPTR_EL3"):
        layout.append("struct z"+name+"_Type {uint64_t zbits;};")
        decl.append("struct z"+name+"_Type z"+name+";")
    for text in decl+layout:
        check(("\n"+text+"\n").encode() in model,"conversion observation ABI "+text)
    check(b"COPY(lbits)(rop, op.data[m]);" in model,"vector slot order")
    source = HEADER+thumb_reset.abi(model)+"\n".join(layout)+"\n"
    source += "".join("extern "+s+"\n" for s in decl)
    return (source+DRIVER.replace("REGS",", ".join("zR"+str(i) for i in range(31)))).encode()


def words(code):
    return struct.pack("<"+"I"*(len(code)+1),len(code),*code)


def invoke(exe,raw):
    p = subprocess.run([exe],input=raw,capture_output=True,timeout=15)
    check(not p.returncode and not p.stderr,f"conversion trial exit {p.returncode} {p.stderr[:180]!r}")
    return p.stdout

LINKS = ("e48378e8e9502653773b4008e8e95043a24a5c115fdc8c53e72fc706a0010f85",
         "7ac8eb7785c427225a9688b2af6d5379d8d01f8df85e24eb1f5ad33affdc7d12")
ANSWER = struct.Struct("<QB")


def forms(packet,arm):
    table = {}
    for tag,name,mask,_ in decode.clauses(packet,arm):
        check(mask.endswith("."*10),"fixed destination or source")
        choices = [("01" if symbol=="." else symbol) for symbol in mask[:-10]]
        for bits in itertools.product(*choices):
            word = int("".join(bits),2)<<10
            check(word not in table,"overlapping float mask")
            table[word] = reference.classify(word,tag,name.split("_")[1])
    check(len(table)==129 and sum(f.valid for f in table.values())==83,"selector coverage")
    return dict(sorted(table.items(),key=lambda kv:(kv[0]>>31,(kv[0]>>22)&3,(kv[0]>>16)&31)))


def compare(data,actual,code):
    if data==actual:
        return
    check(len(data)==len(actual),"different state trace length")
    for j,(want,got) in enumerate(zip(STATE.iter_unpack(data),STATE.iter_unpack(actual),strict=True)):
        if want!=got:
            changes = [(i,hex(x),hex(y)) for i,(x,y) in enumerate(zip(want,got,strict=True)) if x!=y]
            raise ValueError(f"FP step {j} {hex(code[j-1]) if j else 'reset'} "
                             f"state slots (index, expected, observed) {changes[:4]}")
    raise ValueError("unaccounted snapshot bytes")


def prediction(code,table,counts,half):
    machine = reference.Machine(table,counts)
    states = bytearray(STATE.pack(*machine.state()))
    answers = bytearray()
    for w in code:
        states.extend(STATE.pack(*machine.step(w)))
        if half and (w&~1023) in table and table[w&~1023].op=="to_int":
            answers.extend(ANSWER.pack(machine.x[w&31],machine.fpsr))
    return states,answers


def collect(table,binaries=(),scheduler=map):
    # Bound pending trace bytes even when the executor finishes out of order.
    suites = itertools.chain(reference.programs(table),reference.exhaustive(table))
    counters = {"boundary":Counter(),"binary16":Counter()}
    inputs,results = bytearray(),bytearray()
    index = []
    def run(test):
        name,code = test
        half = name=="binary16"
        stats = Counter(programs=1,snapshots=len(code)+1)
        data,answers = prediction(code,table,stats,half)
        raw = words(code)
        for binary in binaries:
            observed = invoke(binary,raw)
            compare(data,observed,code)
            data = observed
        return name,stats,raw,answers,proof.digest(data)
    while batch:=list(itertools.islice(suites,64)):
        for name,counts,raw,answers,observations in scheduler(run,batch):
            counters["binary16" if name=="binary16" else "boundary"].update(counts)
            index.append((name,len(inputs),len(raw),len(results),len(answers),observations))
            inputs.extend(raw)
            results.extend(answers)
        if len(index)%1024==0:
            print("FP programs",len(index),flush=True)
    check(len(results)==(1<<16)*20*ANSWER.size,"wrong binary16 sweep")
    check(counters["binary16"]["to_int"]==20<<16,"missing half conversions")
    return counters,index,{"programs.bin":bytes(inputs),"answers.bin":bytes(results)}


def execute(a,model,lib,changed,source,table):
    if a.archive:
        return collect(table)
    fresh,files,obj = build.load(a.build)
    check(fresh==model and files==lib,"wrong integrated build")
    second = policy.verify_folder(a.policy_build,changed,lib)
    with TemporaryDirectory() as tmp:
        binaries = []
        for i,raw in enumerate((obj,second)):
            folder = Path(tmp).resolve()/str(i)
            folder.mkdir()
            exe = build.link(folder,a.gmp,source,raw,lib,policy=bool(i))
            check(proof.digest(exe.read_bytes())==LINKS[i],"wrong float link")
            binaries.append(exe)
        with ThreadPoolExecutor(max_workers=3) as pool:
            return collect(table,binaries,pool.map)

FALSE = [
    "fromMagnitude .nearestEven false 2 1 2 = 3",
    "fromMagnitude .nearestEven true 3 1 2 = -3",
    "fromMagnitude .nearestAway true 2 1 2 = -2",
    "fromMagnitude .positive true 2 3 4 = -3",
    "fromMagnitude .negative true 2 1 4 = -2",
    "fromMagnitude .zero true 0 3 4 = -1",
    "BitVec.ofInt 32 (2^32 + 7) = 0",
    "BitVec.ofInt 32 (-2^32 - 7) = 7"]


def binary16_check(table,data):
    """Independent cross-check of every exhaustive result and status.

    Python binary64 represents all finite binary16 inputs exactly, including
    their half-unit offsets. NaNs and infinities have separate saturation rules.
    """
    targets = [f for f in table.values() if f.op=="to_int" and f.valid and f.fsize==16]
    rows = ANSWER.iter_unpack(data)
    for pattern in range(65536):
        value, = struct.unpack("<e",pattern.to_bytes(2,"little"))
        finite = math.isfinite(value)
        if finite:
            away = math.floor(value+0.5) if value>=0 else math.ceil(value-0.5)
            rounded = (round(value),math.ceil(value),math.floor(value),math.trunc(value),away)
        for f in targets:
            lo = 0 if f.unsigned else -(1<<(f.isize-1))
            hi = (1<<f.isize)-1 if f.unsigned else (1<<(f.isize-1))-1
            if finite:
                n = rounded[f.mode]
                flags = 1 if n<lo or n>hi else 16 if n!=value else 0
                answer = max(lo,min(n,hi))
            else:
                flags = 1
                answer = 0 if math.isnan(value) else lo if value<0 else hi
            check(next(rows,None)==(answer%(1<<f.isize),flags),"binary16 disagreement")
    check(next(rows,None) is None,"extra binary16 row")
    return len(targets)*65536


def reject_controls(table):
    code = next(c for label,c in reference.programs(table) if label=="disabled")
    expected,_ = prediction(code,table,Counter(),False)
    slots = [0,2,3,7,10,11,12,46,47,110]
    for slot in slots:
        bad = bytearray(expected)
        bad[-STATE.size+8*slot] ^= 4
        try:
            compare(expected,bad,code)
        except ValueError as exc:
            check(f"({slot}, " in str(exc),"wrong snapshot rejection")
        else:
            raise ValueError("accepted corrupted slot "+str(slot))
    return slots


def recorded_oracles():
    """Keep the producer identities in the archived receipts and check the replacement sources."""
    plan = (proof.HERE / "simd_trials/oracles.json").read_bytes()
    return json.loads(proof.run_checker("reconciliation/simd_trials", ["oracles"],
                                        [plan], trailing=[proof.HERE.parents[2]]))


def receipt(a,c,table,observations):
    counters,index,blobs = observations
    totals = counters["boundary"]+counters["binary16"]
    forms_json = [asdict(f) for f in table.values()]
    counts = Counter(form.op for form in table.values() if form.valid)
    check(counts=={"js":1,"to_fp":12,"to_int":60,"mov_to_fp":5,"mov_to_int":5},"legal forms")
    check(totals["CPTR_EL3 trap"]==83 and totals["bad encoding"]==92,"trap count")
    report = dict(combined=build.REPORT,policy=policy.REPORT,decoder_body=decode.BODY,
                  objects=[build.OBJECT,policy.OBJECT],links=LINKS,legal=counts,counts=counters,
                  binary16_check=binary16_check(table,blobs["answers.bin"]),
                  rejected_slots=reject_controls(table),
                  oracle=recorded_oracles()["integrated_float_reference"])
    blobs["driver.c"] = c
    print("Float",totals["programs"],"programs",totals["steps"],"steps",
          totals["snapshots"],"snapshots per build",flush=True)
    module = "IntegratedFloatRounding"
    files = {module:(proof.HERE/(module+".lean")).read_text()}
    imports = "import "+module+"\nopen NiuePay.IntegratedFloatRounding"
    proof.seal(a,REPORT,files,dict(forms=forms_json,traces=index),report,imports,FALSE,blobs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm"))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = p.parse_args()
    check(all(bool(v)==bool(a.out) for v in (a.build,a.policy_build,a.lean_bin,a.gmp)),
          "use --build --policy-build --lean-bin --gmp with --out")
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    changed,_ = policy.apply(model,policy.select(sites))
    check(proof.digest(changed)==policy.MODEL,"different constrained selection")
    code = driver(model)
    check(code==driver(changed),"different observer ABI")
    table = forms(a.packet,a.arm)
    observations = execute(a,model,lib,changed,code,table)
    receipt(a,code,table,observations)


if __name__=="__main__":
    main()
