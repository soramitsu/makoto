#!/usr/bin/env python3
"""Reconstruct the conditional entry blocks in the repaired Arm decoders."""
from collections import defaultdict
import json
from pathlib import Path
import re

import condition_body as body
import execution_writes
import feature_trials as driver
from open_operands import abi,base,check,dims,read
import operand_proofs as proof
from scalar_guards import digest

REPORT = "273696e723acec5e9c9c43302c03b1612f58e59824778f96906e1f606e7581b2"


def adapt(raw):
    """Alpha-convert only the 39 locals and two labels used by the prior controls."""
    steps = body.c_steps(raw)
    pool = defaultdict(list)
    for name,ty in body.C_LOCALS.items():
        pool[ty].append(name)
    labels = {"case_5646":"case_5340","case_5645":"case_5341"}
    sub = dict(labels)
    for op,*args in steps:
        if op == "declare":
            k,ty = args
            check(k not in sub and pool[ty],"wrong declaration")
            sub[k] = pool[ty].pop(0)
    check(len(sub) == len(set(sub.values())) == 41,"wrong substitution")
    renamed = re.sub(r"\b\w+\b",lambda m:sub.get(m[0],m[0]),raw)
    abi.census.correspond(raw.encode(),renamed.encode())
    body.declaration_controls(renamed)
    return renamed


def proof_source(source,raw):
    definition, = re.findall(r"^function ConditionHolds cond = \{.*?^\}",source,re.M|re.S)
    return body.observed(definition,adapt(raw))

GET = """uint64_t zAArch32_CurrentCond(unit zgsz31) {
 __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
 uint64_t zcbz31; zcbz31=z__currentCond;
 goto cleanup_1; goto end_cleanup_2;
 cleanup_1:;goto end_function_3;end_cleanup_2:;end_function_3:;return zcbz31;
 end_block_exception_4:;return UINT64_C(0xdeadc0de);
}"""

PASS = """bool zConditionPassed(unit zgsz31) {
 __label__ cleanup_1,end_cleanup_2,end_function_3,end_block_exception_4;
 bool zcbz31; {uint64_t zgaz31;zgaz31=zAArch32_CurrentCond(UNIT);zcbz31=zConditionHolds(zgaz31);}
 goto cleanup_1; goto end_cleanup_2;
 cleanup_1:;goto end_function_3;end_cleanup_2:;end_function_3:;return zcbz31;
 end_block_exception_4:;return false;
}"""

# Splice out exactly the true branch. Verify the two ends as a single
# program to keep name and label identity, including the returned unit.
OUTER = """{
 __label__ end_function_1,end_block_exception_2;
 unit zcbz31;
 { bool zgaz31; zgaz31=zConditionPassed(UNIT);
   unit zgsz31; if(zgaz31) { } else {zgsz31=UNIT;}
 }
 zcbz31=UNIT;
 end_function_1:;return zcbz31;
 end_block_exception_2:;return UNIT;
}"""


def outer(sail,c):
    left,right = "    if ConditionPassed() then {\n","    };\n    ()\n"
    check(sail.startswith(left) and sail.endswith(right) and sail.count("ConditionPassed") == 1,
          "wrong Sail gate")
    block = sail[len(left):-len(right)]
    check(all(line.startswith("        ") for line in block.splitlines() if line.strip()) and
          block.count("{") == block.count("}") and "execute_" in block,"Sail body")
    check(c.count("zConditionPassed") == 1,"wrong C guard count")
    start = c.index("{",c.index("zConditionPassed")) + 1
    end = c.rindex("} else {")
    inner = c[start:end]
    level = 0
    for token in re.finditer(r'/\*.*?\*/|"(?:[^"\\]|\\.)*"|[{}]',inner,re.S):
        level += int(token[0] == "{")-int(token[0] == "}")
        check(level >= 0,"unbalanced entry")
    check(level == 0 and "zexecute_" in inner,"empty entry")
    abi.census.correspond(OUTER.encode(),(c[c.index("{"):start]+c[end:]).encode())
    return digest(block.encode()),digest(inner.encode())


def gate_controls(s,c):
    for left,right in [(s.replace("ConditionPassed()","true"),c),
                       (s,c.replace("zConditionPassed(UNIT)","true")),
                       (s,c.replace("if (","if (!",1))]:
        try:
            outer(left,right)
        except ValueError:
            continue
        raise ValueError("accepted changed branch")


NATIVE = r"""
static unsigned flags(void) {
  return 8*zPSTATE.zN + 4*zPSTATE.zZ + 2*zPSTATE.zC + zPSTATE.zV;
}
static void record(unsigned x) {
  if (x > 255 || putchar(x) == EOF) exit(4);
}

int main(void) {
  model_init();
  z__InitSystem(UNIT);
  if (have_exception) return 12;
  for (unsigned f = 0; f < 16; ++f) {
    zPSTATE.zN = f >> 3; zPSTATE.zZ = f >> 2 & 1;
    zPSTATE.zC = f >> 1 & 1; zPSTATE.zV = f & 1;
    for (unsigned d = 0; d < 16; ++d) {
      z__currentCond = d;
      unsigned current = zAArch32_CurrentCond(UNIT);
      unsigned predicate = zConditionHolds(d);
      unsigned pass = zConditionPassed(UNIT);
      if (have_exception || flags() != f || z__currentCond != d) return 13;
      record(current); record(predicate); record(pass);
      if (pass) continue;
      uint64_t pc = z_PC, x = zR0, y = zR1;
      unsigned taken = z__BranchTaken;
#define CHECK_SKIP(expr) do { \
  unit status = (expr); \
  if (status != UNIT || have_exception || flags() != f || z__currentCond != d || \
      z_PC != pc || zR0 != x || zR1 != y || z__BranchTaken != taken) return 17; \
  record(flags()); record(z__currentCond); \
} while(0)
      CALLS
    }
  }
  model_fini();
  return 0;
}
"""


def harness(m,parameters):
    parts = ['#include "sail.h"','#include <stdio.h>','#include <stdlib.h>',driver.reset.abi(m)]
    for line in ["uint64_t zAArch32_CurrentCond(unit);","bool zConditionHolds(uint64_t);",
                 "bool zConditionPassed(unit);"]:
        check(("\n"+line+"\n").encode() in m,"gate prototype")
        parts.append(line)
    calls = []
    for k,params in sorted(parameters.items()):
        args = params.split(", ")
        parts.append("unit "+k+"("+params+");")
        values = ["UNIT" if p.startswith("unit ") else "0" for p in args]
        calls.append("CHECK_SKIP("+k+"("+", ".join(values)+"));")
    return ("\n".join(parts)+NATIVE.replace("CALLS","\n      ".join(calls))).encode()


def observations(count):
    data = bytearray()
    skipped = 0
    for f in range(16):
        n,z,c,v = (bool(f & mask) for mask in [8,4,2,1])
        for d in range(16):
            ok = (z,not z,c,not c,n,not n,v,not v,c and not z,not c or z,
                  n == v,n != v,n == v and not z,n != v or z,True,True)[d]
            data.extend([d,ok,ok])
            if not ok:
                skipped += 1
                data.extend([f,d]*count)
    check(skipped == 112,"condition census")
    return bytes(data)


NEGATIVE = ["model 0 0 = true","model 4 0 = false","model 0 15 = false",
            "model 8 10 = true","model 6 8 = true","model 5 12 = true"]


def project(args):
    _,bindings = dims.pinned(args.writes,execution_writes.REPORT)
    _,parents = dims.pinned(args.root/"execution-operands",base.REPORT)
    _,formal = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    sites = json.loads(formal["sites.json"])
    tree = args.packet/"inputs/new/arm-v9.4-a"
    texts = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(texts)
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sc = texts["src/v8_base.sail"]
    check("register __currentCond : bits(4)\n" in sc and
          "function AArch32_CurrentCond () = {\n    return(__currentCond)\n}" in texts["src/fetch.sail"]
          and "function ConditionPassed () = {\n    return(ConditionHolds(AArch32_CurrentCond()))\n}"
          in sc,"changed gate")
    for k,shape in [("zConditionPassed",PASS),("zAArch32_CurrentCond",GET)]:
        abi.census.correspond(shape.encode(),model[spans[k]])
    raw = model[spans["zConditionHolds"]].decode()
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in
             ("EntryCondition","ConditionCode","ConditionProof")}
    files["ConditionObserved"] = proof_source(sc,raw)
    check(bindings["ExecutionOperands.lean"] == parents["ExecutionOperands.lean"],"different basis")
    for k in ("ExecutionWrites","ExecutionOperands"):
        files[k] = bindings[k+".lean"].decode()
    gates,params,targets = {},{},set()
    calls,positions = 0,0
    for k,site in sites.items():
        target,actuals,sail = bodies[k]
        c = model[spans[k]].decode()
        if "ConditionPassed" not in sail and "zConditionPassed" not in c:
            continue
        check(target == site["target"] and
              actuals == [xs for xs,_,_ in site["calls"]]+site["pruned"],"wrong gate target")
        gates[k] = outer(sail,c)
        gate_controls(sail,c)
        params[k] = abi.head(c,k)[0]
        targets.add(target)
        calls += len(site["calls"])
        positions += sum(len(names or [None]) for names,_,_ in site["calls"])
    check((len(gates),len(targets),calls,positions) == (1022,433,1078,5547),"gate domain")
    uses = {}
    traces = json.loads(bindings["traces.json"])
    for kind,idx,n in [("bindings",-2,811),("locals",-1,46)]:
        rows = []
        for r in json.loads(bindings[kind+".json"]):
            key = r[0]
            required = "ConditionPassed" in r[idx]
            trace = r[5 if kind=="bindings" else 3]
            check(required == traces[trace][0] == (key in gates),"wrong entry predicate")
            if required:
                rows.append(r[:3])
        check(len(rows) == n,"changed write count")
        uses[kind] = rows
    native = harness(model,params)
    if args.archive:
        prior = json.loads(read(args.archive/"report.json",1<<20,REPORT))
        response = read(args.archive/"observed.bin",1<<20)
        exe = prior["executable"]
    else:
        response,exe = driver.run(args.packet,args.object,args.gmp.resolve(),
                                  args.clang.resolve(),native,b"")
    check(response == observations(len(gates)),"wrong native gate reply or skip")
    info = dict(model=abi.dec.MODEL,signatures=abi.REPORT,writes=execution_writes.REPORT,
                object=driver.OBJECT,executable=exe,helper=digest(raw.encode()),decoders=len(gates),
                targets=len(targets),calls=calls,arguments=positions,mutations=3*len(gates)+39,
                native_conditions=256,skipped=112*len(gates))
    proof.seal(args,REPORT,files,dict(gates=gates,uses=uses),info,
               "import EntryCondition\nopen NiuePay.Condition",NEGATIVE,
               {"harness.c":native,"observed.bin":response})
    print("Checked 1,022 conditional decoders, 256 NZCV/condition pairs and 114,464 native skips.")


def main():
    parser = proof.parser(__doc__)
    parser.add_argument("--writes",type=Path,required=True)
    parser.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    parser.add_argument("--object",type=Path)
    parser.add_argument("--gmp",type=Path)
    args = parser.parse_args()
    if args.out and not (args.lean_bin and args.object and args.gmp):
        parser.error("supply --lean-bin, --object and --gmp with --out")
    project(args)


if __name__ == "__main__":
    main()
