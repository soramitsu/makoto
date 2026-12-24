#!/usr/bin/env python3
"""A32 data-processing effects and a separately checked Sail 0.19 shift runtime."""
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import effect_a32_helpers as helpers
import effect_a32_lean as lean
import effect_a32_reader as reader
import effect_a32_runtime as runtime
import effect_a32_trials as trials
import execution_sites as sites
import inner_effects
import inner_join
import operand_proofs as proof
from open_operands import abi,base,check,dims,read

REPORT = "956266d303dc6b17fd701b8f08dd22a2e1e6e62480f3d1a48db40db02e3d3b5c"
digest = proof.digest
VMRS = "zexecute_aarch32_instrs_VMRS_Op_AS_txt"
FILE = "src/instrs32.sail"
MODULES = ("EffectA32Words","EffectA32","EffectA32Runtime")


def targets(sigs,decls,model,spans):
    pool = sorted(k for k,r in sigs.items() if r["file"]==FILE)
    check(len(sigs)==2573 and len(pool)==471,"different A32 inventory")
    source = [k for k in pool if "PSTATE.N" in decls[k].body]
    compiled = [k for k in pool if b"zPSTATE.zN =" in model[spans[k]]]
    check(source==compiled and len(source)==69 and VMRS in source,"different flag writers")
    source.remove(VMRS)
    rows,examples = [],[]
    for k in source:
        decl = decls[k]
        sig = sigs[k]
        check(decl.file==FILE and decl.pattern=="("+", ".join(p[0] for p in sig["parameters"])+")",
              "different formal layout "+k)
        s,c = decl.body,model[spans[k]].decode()
        r = reader.project(k,s,c,sig)
        r.update(sailBody=digest(s.encode()),cBody=digest(c.encode()))
        rows.append(r)
        examples.append((k,s,c,sig))
    return rows,examples


def bindings(rows,table,parent,abi_calls):
    names = {r["target"]:r for r in rows}
    result = []
    headers = json.loads(table["headers.json"])
    labels = json.loads(table["labels.json"])
    programs = json.loads(table["sites.json"])
    pos = json.loads(parent["positions.json"])
    singles = {(decoder,t,n) for decoder,t,n,count,gated,h in headers
               if count==1 and gated and h is None}
    check(len(labels)==11235 and len(headers)==3909,"different site universe")
    for n,((decoder,i,t),(gated,p)) in enumerate(zip(labels,programs,strict=True)):
        if t not in names:
            continue
        params = names[t]["parameters"]
        record = abi_calls[decoder]
        idx = pos["calls"][decoder][i]
        check(gated and i==0 and (decoder,t,n) in singles and record["target"]==t and
              len(record["calls"])==1 and len(pos["rows"][idx])==len(params) and
              all(len(v)==len(params) for v in record["calls"][i]),"different argument positions")
        result.append([n,decoder,i,t,p,idx,record["calls"][i]])
    expected = {(k,i,v["target"]) for k,v in abi_calls.items() if v["target"] in names
                for i in range(len(v["calls"]))}
    check({tuple(x[1:4]) for x in result}==expected and len(result)==len(expected)==146 and
          {x[3] for x in result}==names.keys() and len({x[4] for x in result})==57 and
          sum(len(x[6][0]) for x in result)==675,"missing transfer")
    return result


def boundaries(files,model,spans):
    """Check the concrete constraint choice separately from the PC interface."""
    text = "\n".join(files.values())
    def body(k):
        return model[spans["z"+k]].decode()
    def source(k):
        x, = re.findall(r"^function "+k+r" [^=\n]+ = \{.*?^}",text,re.M|re.S)
        return x
    names = ("ALUExceptionReturn","ALUWritePC","BXWritePC","BranchWritePC","BranchTo",
             "SelectInstrSet","CurrentInstrSet","R_read","R_set","Rmode_read","Rmode_set",
             "LookUpRIndex","ConstrainUnpredictable")
    s = {k:source(k) for k in names}
    c = {k:body(k) for k in (*names,"__UNKNOWN_Constraint","undefined_Constraint")}
    check("enum SRType = {"+", ".join("SRType_"+x for x in reader.KINDS)+"}" in text,
          "source shift order")
    check("function __UNKNOWN_Constraint () = undefined" in text and
          "function __UNKNOWN_boolean() : unit -> bool = undefined" in text and
          "function ConstrainUnpredictableBool which = {\n    return(__UNKNOWN_boolean())\n}" in text,
          "different unknowns")
    check("PSTATE.M == M32_User | PSTATE.M == M32_System" in s["ALUExceptionReturn"] and
          "assert(c == Constraint_UNDEF | c == Constraint_NOP)" in s["ALUExceptionReturn"] and
          "let c : Constraint = ConstrainUnpredictable(Unpredictable_ALUEXCEPTIONRETURN);" in
          s["ALUExceptionReturn"] and "return(__UNKNOWN_Constraint())" in s["ConstrainUnpredictable"],
          "different constraint policy")
    for k,a,b in [("ConstrainUnpredictable","z__UNKNOWN_Constraint(UNIT)","zwhich"),
                  ("__UNKNOWN_Constraint","zundefined_Constraint(UNIT)",""),
                  ("undefined_Constraint","zConstraint_NONE","")]:
        check(c[k].count(a)==1 and (not b or c[k].count(b)==1) and
              re.search(r"\b(zcbz3\d+) = "+re.escape(a)+r";[^{}]*?return \1;",c[k]),
              "different undefined reply")
    for piece in ("zConstrainUnpredictable(zUnpredictable_ALUEXCEPTIONRETURN)",
                  "eq_zConstraint(zc, zConstraint_UNDEF)","eq_zConstraint(zc, zConstraint_NOP)",
                  '"src/v8_base.sail:42344.58-42344.59"'):
        check(piece in c["ALUExceptionReturn"],"different compiled constraint")
    check("if [address[1]] == 0b1 & ConstrainUnpredictableBool(Unpredictable_A32FORCEALIGNPC)"
          in s["BXWritePC"] and
          re.search(r"if \(\w+\) \{\s+(\w+) = false;\s+} else \{\s+\1 = false;",c["BXWritePC"]),
          "different alignment policy")
    return [{k:digest(v.encode()) for k,v in side.items()} for side in (s,c)]


def load(a):
    _,parent = dims.pinned(a.root/"execution-operands",base.REPORT)
    _,site = dims.pinned(a.operands/"sites",sites.REPORT)
    _,ops = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,join = dims.pinned(a.inner/"join",inner_join.REPORT)
    _,previous = dims.pinned(a.inner/"effects",inner_effects.REPORT)
    check(all(join[k]==v for k,v in site.items() if k.endswith(".lean") or
              k in ("labels.json","sites.json")) and all(parent[k]==site[k] for k in
              ("ExecutionRows.lean","ExecutionOperands.lean")),"different site dependencies")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    files = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(files)
    check(abi.dec.MODEL==trials.native.MODEL,"wrong C model")
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sigs = json.loads(ops["signatures.json"])
    rows,examples = targets(sigs,decls,model,spans)
    prior = json.loads(previous["targets.json"])
    check(len(set(prior))==64 and set(prior).isdisjoint(r["target"] for r in rows),
          "overlapping execution-family credit")
    calls = bindings(rows,join,parent,json.loads(ops["sites.json"]))
    bodies = helpers.sources(files,model,spans)
    bounds = boundaries(files,model,spans)
    source = {k[:-5]:v.decode() for k,v in join.items() if k.endswith(".lean")}
    for k in MODULES:
        source[k] = (proof.HERE/(k+".lean")).read_text()
    return source,rows,calls,examples,bodies,bounds,trials.harness(model,rows)


def controls(examples,bodies,lib):
    counts = Counter()
    def reject(label,f,*args):
        try:
            f(*args)
        except ValueError:
            counts[label] += 1
        else:
            raise ValueError("accepted "+label)
    def edit(s,a,b):
        check(a in s and a!=b,"absent control "+a)
        return s.replace(a,b,1)
    for k,s,c,sig in examples:
        reject("Sail flag",reader.project,k,edit(s,"PSTATE.N","PSTATE.V"),c,sig)
        reject("C flag",reader.project,k,s,edit(c,"zPSTATE.zN =","zPSTATE.zV ="),sig)
        if "zALUExceptionReturn(" in c:
            reject("C trap",reader.project,k,s,edit(c,"if (have_exception)","if (zsetflags)"),sig)
            reject("C transfer",reader.project,k,s,edit(c,"zALUWritePC(","zALUExceptionReturn("),sig)
        if "zR_set(" in c:
            reject("register write",reader.project,k,s,edit(c,"zR_set(","zR_set_changed("),sig)
        if "zAddWithCarry(" in c:
            reject("mask index",reader.project,k,s,
                   edit(c,">> INT64_C(3)",">> INT64_C(2)"),sig)
        if "mult_int(" in c:
            reject("multiply",reader.project,k,s,edit(c,"mult_int(","add_int("),sig)
        if "UINT64_C(32) , true" in c:
            reject("conversion",reader.project,k,s,edit(c,"UINT64_C(32) , true","UINT64_C(64) , true"),sig)
    sail,c = bodies
    for k,x,y in (("ASR_C","arith_shiftr(","shiftr("),("LSR_C","shiftr(","shiftl("),
                  ("RRX_C","zBit(zcarry_in)","zBit(UINT64_C(0))")):
        def changed():
            left,right = helpers.machine(sail,{**c,k:edit(c[k],x,y)})
            check(helpers.wires(left,1,k[:-2])==helpers.wires(right,1,k[:-2]),"different shift")
        reject(k,changed)
    reject("signed sum",helpers.arithmetic,sail,
           {**c,"AddWithCarry":edit(c["AddWithCarry"],"sail_signed(","sail_unsigned(")})
    reject("wrong carry",helpers.arithmetic,
           {**sail,"AddWithCarry":edit(sail["AddWithCarry"],"UInt(carry_in)","UInt(x)")},c)
    reject("runtime",runtime.repair,lib["sail.c"]+b" ")
    return counts


def native_checks(a,driver,rows,library,programs):
    data,groups = {},{}
    for patched,name in ((False,"baseline"),(True,"clamped")):
        inputs,expected,counts,details = trials.cases(rows,patched)
        check(counts==({"normal":77680,"pc":448,"blocked":28} if patched else
              {"normal":70319,"pc":448,"blocked":28,"regression":1,"excluded":7360}),
              "different native domain")
        key = name+".bin"
        if a.archive:
            raw = read(a.archive/key,16<<20)
        else:
            raw,programs[name] = runtime.run(library,a.object,a.gmp.resolve(),
                                a.clang.resolve(),driver,inputs,patched)
        trials.compare(raw,expected,details)
        data[key] = raw
        groups[name] = dict(counts=counts,inputs=digest(inputs),bytes=len(raw))
    return data,groups


def main():
    p = proof.parser(__doc__)
    p.add_argument("--operands",type=Path,required=True)
    p.add_argument("--inner",type=Path,required=True)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    files,rows,calls,examples,bodies,bounds,driver = load(a)
    addition = helpers.arithmetic(*bodies)
    shifts = helpers.shifts(*bodies)
    files["EffectA32Rows"] = lean.program(rows,calls,shifts)
    library,patch = runtime.runtime(a.packet)
    changes = controls(examples,bodies,library)
    check(sum(changes.values())==357,"different mutation coverage")
    if a.archive:
        prior = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        logs,programs = prior["logs"],prior["executables"]
    else:
        programs = {}
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    audited = proof.validate(files,logs)
    check(len(files)==37 and audited==342,"different proof dependency count")
    data,native = native_checks(a,driver,rows,library,programs)
    data.update({k+".lean":v.encode() for k,v in files.items()})
    data.update({"targets.json":proof.serialized([r["target"] for r in rows]),
                 "rows.json":proof.serialized(rows),"calls.json":proof.serialized(calls),
                 "addition.json":proof.serialized(addition),"wires.json":proof.serialized(shifts),
                 "trial.c":driver,"arith-shiftr.patch":patch})
    report = dict(model=abi.dec.MODEL,object=trials.native.OBJECT,signatures=abi.REPORT,
                  operands=base.REPORT,sites=sites.REPORT,join=inner_join.REPORT,
                  earlier=inner_effects.REPORT,file=FILE,targets=len(rows),excluded=VMRS,
                  calls=len(calls),programs=len({r[4] for r in calls}),arguments=675,
                  methods=Counter("adc" if "AddWithCarry(" in s else
                          "multiply" if " * " in s else "logical" for _,s,_,_ in examples),
                  source_steps=sum(r["source_steps"] for r in rows),
                  c_steps=sum(r["c_steps"] for r in rows),
                  machine_conversions=sum(len(r["conversions"]) for r in rows),
                  native=native,executables=programs,runtime=trials.native.reset.NEW_RUNTIME,
                  corrected=runtime.FIXED,controls=changes,normal_shifts=1025,rejected_rrx=255,
                  helpers=[{k:digest(v.encode()) for k,v in side.items()} for side in bodies],
                  boundary=bounds,modules=len(files),audited=audited,logs=logs,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    sha = digest(data["report.json"])
    check(sha==REPORT,"different A32 report "+sha)
    if a.archive:
        check({f.name for f in a.archive.iterdir()}==data.keys(),"different A32 inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 68 A32 targets, 146 conditional sites, 675 arguments,"
          " 1,025 shifts, 357 controls, 78,128 clamped native returns,"
          " 28 blocked constraints, one baseline ASR regression and",
          audited,"proof dependencies.",sha)


if __name__=="__main__":
    main()
