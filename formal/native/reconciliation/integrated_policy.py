"""Qualify a second joint build with legal replies to asserted constraint choices."""
import json
import argparse
from pathlib import Path
import subprocess

import integrated_build as build
import operand_proofs as proof
from operand_proofs import abi, check, read, digest, serialized

MODEL = "74b5d1e22aca1a8baaeadbc633f640eac2c1a6bba1ddf7afcf3a1a37fca46014"
OBJECT = "b57f60bd865fd8bcedba88e2282fe183bb0b1cb9c56525123e33538e569a1ec1"
EXECUTABLE = "6fffa741399b2e97a4923c4b6b41d4e0a7dc5ee54d7ec94c5a4d7ca81cbdcb65"
REPORT = "49d9fbd14e2ae3a0388ff21f6231bf8d8dfc3a256f1bf32290878a4a7e5a1597"
CALL = "zConstrainUnpredictable"
CONSTRAINT_REPORT = "ec8f9afe0b529858d1574614ab868170cf354173a502f4c5a478bc9d27e89a3a"
READER = proof.HERE/"constraint_guards"
FALLBACK = "Constraint_NONE"


def native(mode,*items):
    from dispatch_audit import invoke
    return invoke("constraint_guards",[mode],*items)


def source_rows(packet):
    base = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(base/k,12<<20,h) for k,h in abi.source.pin.arm(base,"new")[0]["inputs"]}
    rows = json.loads(native("source",list(files),*files.values()))
    return rows,b"\n".join(files.values()).decode()


def source(packet):
    rows,text = source_rows(packet)
    return {(name,line):(key,items) for name,line,key,items,_ in rows},text


def select(sites):
    return json.loads(native("select",list(sites.values())))


def apply(code,rules):
    span = abi.census.index(code)[CALL]
    patch,model = native("edit",[span.start,span.stop,rules],code).split(b"\n",1)
    return model,json.loads(patch).encode()


def constraint_inputs(packet,arm,plan):
    records,text = source_rows(packet)
    rules = json.loads(native("select",[[key,v] for _,_,key,v,_ in records]))
    model,files,_ = build.inputs(packet,arm)
    repaired,_ = apply(model,rules)
    check(digest(repaired)==MODEL,"changed model")
    spans = abi.census.index(repaired)
    where = spans[CALL]
    previous = native("recover",[where.start,where.stop,rules],repaired,model).decode()
    code = repaired.decode()
    keys,values = [abi.compare_enum(k,text,code) for k in ("Unpredictable","Constraint")]
    check((len(keys),len(values),values[2],values[4])==(79,29,"Constraint_UNDEF","Constraint_NOP"),
          "constraint enum")

    # Keep the independent old fallback and return-path readers.
    def body(name):
        return previous if name==CALL else repaired[spans[name]].decode()
    names = ["zUnpredictable_"+k for k in ("BASEOVERLAP","DATAOVERLAP","LDPOVERLAP",
             "MOPSOVERLAP31","VMSR","WBOVERLAPLD","WBOVERLAPST")]
    proof.observation_choices(text,code,body,names)
    alu = body("zALUExceptionReturn").strip()
    pin = digest(alu.encode())
    check(pin==plan["alu"],"ALU body")
    native("assumptions",proof.return_observation(alu),text.encode(),repaired,files["sail.h"],
           files["sail_failure.c"],read(READER/"ALUExceptionReturn.sail",65536))
    ranges = [[k,s.start,s.stop] for k,s in spans.items()]
    table,other,failures,rejected = json.loads(native("scan",records,ranges,rules,repaired))
    data = dict(guards=table,unguarded=other,rules=list(rules.items()),keys=keys,values=values)
    report = dict(policy=REPORT,alu=pin,assertions=len(table),unguarded=len(other),
                  oldFailures=failures,rejected=rejected)
    return data,report


def constraints(a):
    plan = json.loads(read(READER/"claims.json",1<<20))
    data,report = constraint_inputs(a.packet,a.arm,plan)
    rows = [data[k] for k in ("guards","rules","keys","values","unguarded")]
    module = native("render",rows,read(READER/"ConstraintRows.lean.in",65536)).decode()
    files = dict(IntegratedPolicy=(proof.HERE/"IntegratedPolicy.lean").read_text(),ConstraintRows=module)
    print(report,flush=True)
    proof.seal(a,CONSTRAINT_REPORT,files,data,report,plan["imports"],plan["controls"])


def inputs(packet,arm):
    sites,_ = source(packet)
    rules = select(sites)
    before,files,_ = build.inputs(packet,arm)
    model,patch = apply(before,rules)
    check(digest(model)==MODEL,"changed policy source")
    return model,files,patch,rules


def verify_folder(folder,model,files):
    check(read(folder/"armv9.c",512<<20,MODEL)==model,"changed policy input")
    for name,data in files.items():
        check(read(folder/"lib"/name,1<<20)==data,"changed runtime")
        if name.endswith(".h"):
            check(read(folder/name,1<<20)==data,"changed build header")
    read(folder/"armv9",128<<20,EXECUTABLE)
    return read(folder/"armv9.o",128<<20,OBJECT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","build","gmp"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm"))
    parser.add_argument("--constraints",action="store_true",help="check the guards and replay the policy proof")
    parser.add_argument("--lean-bin",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    if a.constraints:
        check(not a.gmp and not a.build,"do not use --gmp or --build for --constraints")
        return constraints(a)
    check(not a.lean_bin,"use --lean-bin only for --constraints")
    model,files,patch,rules = inputs(a.packet,a.arm)
    items = {"constraints.patch":patch,"rules.json":serialized(rules)}
    report = dict(parent=build.REPORT,model=MODEL,object=OBJECT,executable=EXECUTABLE,
                  runtime=build.RUNTIME,files={k:digest(v) for k,v in items.items()})
    items["report.json"] = serialized(report)
    pin = digest(items["report.json"])
    print("Policy",pin,len(rules),"changed keys",flush=True)
    check(pin==REPORT,"different policy report")
    if a.out:
        check(a.build and a.gmp and not a.build.exists() and not a.out.exists(),
              "use a new --build, --out and specify --gmp")
        exe = build.compile_model(a.build,a.gmp,model,files,policy=True)
        check(exe==EXECUTABLE,"unexpected complete link "+exe)
        verify_folder(a.build,model,files)
        r = subprocess.run([(a.build/"armv9").resolve(),"--help"],check=True,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
        check(digest(r.stdout)=="88431e70b862a9aaffd1c31726f77d98427abca07b5a87a5df403d7dee7413c0",
              "wrong emulator interface")
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        if a.build:
            verify_folder(a.build,model,files)
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong policy inventory")
        for k,v in items.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)


if __name__=="__main__":
    main()
