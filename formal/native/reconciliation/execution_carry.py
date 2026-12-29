#!/usr/bin/env python3
"""Immediate and carry pairs at all 17 A32 and Thumb expansion sites."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

import execution_helpers as helpers
import execution_helpers_paths as path
import execution_writes as writes
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, parent as base, check, read

driver, digest = helpers.native.driver,helpers.digest
REPORT = "517e46d995387b89f2e2b95c42e016126721552ac4888c98e64f10ae1f98439c"
PAIR = "struct ztuple_z8z5bv32zCz0z5bv1z9"
NAMES = ("A32ExpandImm_C","T32ExpandImm_C")
KEYS = (*NAMES,"ROR_C","Shift_C")
HEAD = PAIR+""" zgaz31; {"""
THUMB = """uint64_t zgaz32; {
   uint64_t zgaz33; zgaz33 = (zi << 3) | zimm3;
   zgaz32 = (zgaz33 << 8) | zimm8; }"""
TAIL = """uint64_t zgaz34; zgaz34 = zPSTATE.zC;
   zgaz31 = zCALL(ARG, zgaz34); }
   unit zgsz31; {
     uint64_t ztup__0; ztup__0=zgaz31.ztup0;
     uint64_t ztup__1; ztup__1=zgaz31.ztup1;
     { zimm32=ztup__0; unit zgsz32; zgsz32=UNIT; }
     zcarry=ztup__1; zgsz31=UNIT;"""


def transfer(source,c,t):
    name = NAMES[t]
    argument = "(i @ imm3) @ imm8" if t else "imm12"
    check(source.count("(imm32, carry) = "+name+"("+argument+", PSTATE.C);") == 1 and
          c.count("z"+name+"(") == 1,"different expansion")
    off = c.index("z"+name+"(")
    block = c[c.rindex(PAIR,0,off):c.index("goto finish_match",off)]
    skeleton = HEAD+(THUMB if t else "")+TAIL.replace("CALL",name).replace("ARG","zgaz32" if t else "zimm12")
    abi.census.correspond(skeleton.encode(),block.encode())
    return digest(block.encode())


def binding(r,history,traces):
    k,i,j,x,y,h,contracts,locations = r
    t = h in (29,30)
    second = h in (27,29)
    key = ("second_" if second else "first_")+("t32_carry" if t else "a32_carry")
    check(h in (27,28,29,30) and x == ("carry" if second else "imm32") and
          contracts == ["carry",key,"ConditionPassed"] and len(locations) == 2,
          "different tuple component")
    width = 1 if second else 32
    parts = ["join",8,["join",3,["field",26,1],["field",12,3]],["field",0,8]]
    payload = parts if t else ["field",0,12]
    claim = [True,["bits",["num",width]],["plain",["bits",width,0]],
             [[["num",1],["reply",key,payload,["reply","carry"]]]]]
    check(traces[h] == claim,"different write trace")
    raw = history[k,i,j]
    check(raw[:2] == (x,y),"changed binder")
    for prefix,tree in zip(("","z"),raw[-2:],strict=True):
        def ident(s):
            return ["id",prefix+s]
        inp = (["concat",["concat",ident("i"),ident("imm3")],ident("imm8")]
               if t else ident("imm12"))
        call = ["t32_carry" if t else "a32_carry",inp,["carry"]]
        start = ["lit","0b0"] if second else ["bits_zero",32]
        check(tree == ["writes",start,["second" if second else "first",call]],"different history")
    return t,second


def load(a):
    report,artifact = dims.pinned(a.writes,writes.REPORT)
    check(report["model"] == abi.dec.MODEL == driver.MODEL and
          report["operands"] == base.REPORT,"different parent")
    traces = json.loads(artifact["traces.json"])
    rows = [r for r in json.loads(artifact["bindings.json"])
            if any(name.endswith(("a32_carry","t32_carry")) for name in r[6])]
    history = {r[:3]:r[3:8] for r in dims.open_positions(a.arm,a.root)
               if r[6][0]=="writes" and "32_carry" in str(r[6])}
    check(len(rows) == len(history) == 34 and len({tuple(r[:2]) for r in rows}) == 17 and
          {tuple(r[:3]) for r in rows} == history.keys(),"incomplete carry positions")
    groups = defaultdict(list)
    for r in rows:
        t,second = binding(r,history,traces)
        switched = [*r[:5],r[5]+(1 if second else -1),*r[6:]]
        try:
            binding(switched,history,traces)
        except ValueError as exc:
            check(str(exc) == "different tuple component","wrong swapped-trace rejection")
        else:
            raise ValueError("accepted swapped trace")
        groups[r[0],r[1],t].append((r[2],second,r[-1][1][0]))
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    data = {k:read(tree/k,12<<20,h).decode() for k,h in pins}
    _,callers = abi.source_syntax(data)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    source,c,_ = helpers.read_helpers("\n".join(data.values()),model,spans)
    programs = [{k:x[k] for k in KEYS} for x in (source,c)]
    sites,blocks,examples = [],{},{}
    for (k,i,t),members in groups.items():
        (j,second,line),(m,first,other) = members
        check(i == 0 and j == 0 and m in (1,2) and second and not first and line == other,
              "unpaired transfer")
        texts = callers[k][2],model[spans[k]].decode()
        blocks[k] = transfer(*texts,t)
        examples[t] = texts
        sites.append([k,i,m,j,t])
    check(len(sites) == 17 and sum(s[-1] for s in sites) == 9,"wrong site domain")
    return artifact,sites,rows,programs,blocks,examples,harness(model)


def project(sail,c):
    machines = [path.Machine(compiled,{k:path.parse(v,k,compiled) for k,v in programs.items()})
                for compiled,programs in [(False,sail),(True,c)]]
    tables = {}
    for t,key in enumerate(NAMES):
        for ci in (0,1):
            rows = []
            for i in range(32):
                data = tuple(range(2,9))+path.const(i,5)
                carry = path.const(ci,1)
                a = machines[0].invoke(key,data,carry)
                v,k = machines[1].invoke(key,path.pad(data),path.pad(carry))
                b = path.narrow(v,32),path.narrow(k,1)
                check(len(a[0]) == 32 and len(a[1]) == 1 and a == b and
                      all(0 <= wire <= 8 for wire in a[0]+a[1]),"different tuple "+key)
                rows.append((a,b))
            tables[t,ci] = rows
    return tables,[m.count for m in machines]


DRIVER = r"""
static void record(struct ztuple_z8z5bv32zCz0z5bv1z9 pair) {
    if (have_exception || pair.ztup0 > UINT32_MAX || pair.ztup1 > 1) exit(10);
    if (fwrite(&pair.ztup0,sizeof(uint64_t),1,stdout)!=1 ||
        fwrite(&pair.ztup1,sizeof(uint64_t),1,stdout)!=1) exit(11);
}

int main(void) {
    model_init();
    if (z__InitSystem(UNIT) != UNIT || have_exception) return 12;
    for (int ci=0;ci<2;ci++) {
        for (int x=0;x<4096;x++) {
            record(zA32ExpandImm_C(x,ci));
            record(zT32ExpandImm_C(x,ci));
        }
    }
    model_fini();
    return fflush(stdout) != 0;
}
"""


def harness(model):
    signatures = [PAIR+" {\n  uint64_t ztup0;\n  uint64_t ztup1;\n};",
                  *(PAIR+" z"+k+"(uint64_t, uint64_t);" for k in NAMES)]
    check(all(("\n"+s+"\n").encode() in model for s in signatures),"wrong tuple ABI")
    return "\n".join(['#include "sail.h"','#include <stdio.h>','#include <stdlib.h>',
                      driver.reset.abi(model),*signatures,DRIVER]).encode()


def observations(tables):
    return b"".join(struct.pack("<QQ",*(helpers.native.render(p,x) for p in tables[t,ci][x>>7][0]))
                    for ci in (0,1) for x in range(4096) for t in (0,1))


PROOF = """
theorem paired : emitted = sail := by rfl
theorem checked : sites.length = 17 ∧ (sites.filter (·.thumb)).length = 9 ∧
    sites.all (fun p => p.call == 0 && p.carry == 0 && p.imm > 0) = true := by decide

theorem every_site (p : Site) (mem : p ∈ sites) (second ci passed : Bool) (word : Nat)
    (init : Expr) :
    (p.call == 0 && p.carry == 0 && p.imm > 0) = true ∧
    observe ⟨word,passed,reply (pair true emitted) ci⟩ true (trace p.thumb second) =
      supplied (pair false sail) p.thumb second ci passed word ∧
    observe ⟨word,passed,reply (pair false sail) ci⟩ false
      { trace p.thumb second with start := .plain init } =
      supplied (pair false sail) p.thumb second ci passed word :=
  ⟨List.all_eq_true.mp checked.2.2 p mem,(entry _ _ paired _ _ _ _ _).1,
    overridden _ _ _ _ _ _ _⟩

example : pair false sail false true 0 = (0,1) := by decide
example : pair false sail true true 0 = (0,1) := by decide
example : pair true emitted false false 258 = (2147483648,1) := by decide
example : pair true emitted true false 1024 = (2147483648,1) := by decide
example : pair true emitted false true 256 ≠ (0,1) := by decide
example : pair true emitted true true 1152 ≠ (1073741824,1) := by decide

#print axioms paired
#print axioms checked
#print axioms every_site
end NiuePay.ExecutionCarry
"""


def table(sites,tables):
    lines = ["import ExecutionCarry","namespace NiuePay.ExecutionCarry",
             "open ExecutionWrites","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 8000000"]
    def arr(xs):
        return "["+",".join(xs)+"]"
    def cell(v):
        def bits(ns):
            return arr(map(str,ns))
        return "⟨"+bits(v[0])+","+bits(v[1])+",by decide,by decide⟩"
    for i,name in enumerate(("sail","emitted")):
        def bank(t,ci):
            return arr(cell(v[i]) for v in tables[t,ci])
        lines.extend([f"def {name} : Bank where","  rows := fun t ci =>",
                      "    if t then (if ci then "+bank(1,1)+" else "+bank(1,0)+")",
                      "    else (if ci then "+bank(0,1)+" else "+bank(0,0)+")",
                      "  size := by intro t ci; cases t <;> cases ci <;> rfl"])
    lines.extend(["structure Site where","  decoder : String","  call : Nat","  imm : Nat",
                  "  carry : Nat","  thumb : Bool","def sites : List Site := [",
                  ",\n".join(f'  ⟨"{k}",{i},{m},{j},{str(t).lower()}⟩' for k,i,m,j,t in sites)+"]",PROOF])
    return "\n".join(lines)


def controls(programs,cases):
    edits = {}
    def reject(label,fn,*args):
        try:
            fn(*args)
        except ValueError as e:
            edits[label] = str(e).split(":")[0]
        else:
            raise ValueError("accepted mutation "+label)
    def edit(s,old,new):
        check(old in s and old!=new,"inactive edit "+old)
        return s.replace(old,new,1)
    for i,key,old,new in [
        (0,"A32ExpandImm_C","2 * UInt","1 * UInt"),
        (0,"T32ExpandImm_C","carry_out = carry_in","carry_out = 0b0"),
        (0,"Shift_C","return((result, carry_out))","return((result, carry_in))"),
        (0,"ROR_C","result['N - 1]","result['N - 2]"),
        (1,"A32ExpandImm_C",".ztup1 = zcarry_out;",".ztup1 = UINT64_C(0b0);"),
        (1,"T32ExpandImm_C","zcarry_out = zcarry_in;","zcarry_out = UINT64_C(0b0);"),
        (1,"Shift_C",".ztup1 = zcarry_in;",".ztup1 = UINT64_C(0b0);"),
        (1,"ROR_C","INT64_C(1)","INT64_C(2)")]:
        changed = list(programs)
        changed[i] = {**programs[i],key:edit(programs[i][key],old,new)}
        reject(("C " if i else "Sail ")+key,project,*changed)
    for t,(s,c) in cases.items():
        name = NAMES[t]
        reject(name+" order",transfer,edit(s,"(imm32, carry)","(carry, imm32)"),c,t)
        reject(name+" carry",transfer,s,edit(c,"zPSTATE.zC","zPSTATE.zN"),t)
        reject(name+" second",transfer,s,edit(c,"zcarry = ztup__1","zcarry = ztup__0"),t)
    return edits


def main():
    p = proof.parser(__doc__)
    p.add_argument("--writes",type=Path,required=True)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    artifact,sites,rows,programs,blocks,cases,source = load(a)
    tables,visits = project(*programs)
    edits = controls(programs,cases)
    check(len(edits) == 14 and len(blocks) == 17,"missing controls")
    expected = observations(tables)
    runtime = base.values.runtime(a.packet)
    files = {k:artifact[k+".lean"].decode() for k in
             ("ExecutionOperands","ExecutionWrites","ExecutionWritesRows")}
    for k in ("ExecutionHelpers","ExecutionCarry"):
        files[k] = (proof.HERE/(k+".lean")).read_text()
    files["CarryRows"] = table(sites,tables)
    if a.archive:
        previous = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        program,logs = previous["executable"],previous["logs"]
        raw = read(a.archive/"observed.bin",1<<20)
    else:
        raw,program = driver.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),source,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(raw == expected and len(raw) == 262144,"different native expansion")
    audited = proof.validate(files,logs)
    check(audited == 70,"unexpected proof dependency count")
    data = {k+".lean":v.encode() for k,v in files.items()}
    unique = [[t,ci,tables[t,ci]] for t,ci in tables]
    data.update({"positions.json":proof.serialized([r[:3] for r in rows]),
                 "sites.json":proof.serialized(sites),"patterns.json":proof.serialized(unique),
                 "observed.bin":raw,"carry.c":source})
    report = dict(positions=len(rows),calls=len(sites),writes=writes.REPORT,
                  traces=Counter(str(r[5]) for r in rows),transfers=blocks,
                  model=abi.dec.MODEL,object=driver.OBJECT,runtime=digest(proof.serialized(runtime)),
                  executable=program,pairs=len(raw)//16,controls=edits,swapped=len(rows),
                  statements=dict(sail=visits[0],c=visits[1]),
                  bodies=[{k:digest(v.encode()) for k,v in pair.items()} for pair in programs],
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    sha = digest(data["report.json"])
    check(sha == REPORT,"different carry report "+sha)
    if a.archive:
        check({f.name for f in a.archive.iterdir()} == data.keys(),"different carry inventory")
        for k,v in data.items():
            check(read(a.archive/k,1<<20) == v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 34 tuple components, 16384 native pairs, 48 controls and"
          " 70 proof dependencies.",sha)


if __name__ == "__main__":
    main()
