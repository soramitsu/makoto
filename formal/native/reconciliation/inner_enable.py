#!/usr/bin/env python3
"""SVE access control up to the architectural exception request."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import inner_effects as effects
import inner_enable_paths as paths
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, parent as base, check, read

REPORT = "2759e6913c361a0ef44bb8ddfda933c5b5fc97927974b87cffd7ef2b2770fab1"
digest = proof.digest
native = effects.native


TAKE = "AArch64_TakeException"
DEBUG = TAKE+"InDebugState"
STOP = "EndOfInstruction"
EXTRA = (TAKE,DEBUG,STOP,"EDSCR_read","ThisInstrAddr","ExceptionSyndrome")


def boundary_check(mode,values,*inputs):
    return proof.run_checker("reconciliation/enable_boundary",[mode],
                             [proof.serialized(values),*inputs])


def load(text,model,spans):
    keys = paths.HELPERS+EXTRA
    c = {k:model[spans["z"+k]].decode() for k in keys}
    getters = [[bank,key,low,width,model[spans["z_get_"+bank+"_Type_"+key]].decode()]
               for bank,parts in paths.FIELDS.items() for key,(low,width) in parts.items()]
    template = (proof.HERE/"enable_boundary/getter.c.in").read_bytes()
    sail,fields = json.loads(boundary_check("project",[keys,getters],text.encode(),template))
    return sail,c,fields


def boundary(s,c):
    source = [s[k] for k in ("EDSCR_read","ThisInstrAddr","ExceptionSyndrome")]
    reads = [proof.helper_c("z"+k,c[k]) for k in ("EDSCR_read","ThisInstrAddr")]
    boundary_check("boundary",[*source,c["EDSCR_read"],c["ExceptionSyndrome"],*reads])


def interruption(s,c):
    rows = [[s[k],proof.helper_c("z"+k,c[k])[2]] for k in (STOP,DEBUG,TAKE)]
    return json.loads(boundary_check("exits",rows))


def matrix(mode,*parts):
    return proof.run_checker("reconciliation/enable_matrix",[mode],parts)


def harness(model):
    return matrix("harness",model,effects.ABI.encode(),native.reset.abi(model).encode(),
                  (proof.HERE/"enable_matrix/el3.c.in").read_bytes())


def decisions(columns,roots):
    return matrix("table",proof.serialized([columns,roots,paths.FIELDS]),
                  (proof.HERE/"enable_matrix/selectors.json").read_bytes(),
                  (proof.HERE/"enable_matrix/EnableRows.lean.in").read_bytes()).decode()


def expected(machine,cases):
    # Run the independent language interpreters on separate environments.
    outcomes = []
    for row in cases:
        ctx = row.copy()
        for key in ("EL3SDDUndefPriority","EL3SDDUndef"):
            ctx[key] = machine.run(key,ctx)
        outcomes.append(machine.run(paths.ROOT,ctx))
    return matrix("observations",proof.serialized(outcomes))


def controls(s,c):
    edits = []
    for lang,k,x,y in [
        (s,"CheckSVEEnabled","SM == 0b1","SM == 0b0"),
        (c,"CheckSVEEnabled","zHaveSME(","zHaveSVE("),
        (s,"CheckOriginalSVEEnabled","CPTR_EL2[TZ]","CPTR_EL2[TFP]"),
        (c,"CheckOriginalSVEEnabled","_Type_EZ(","_Type_TFP("),
        (s,"CheckSMEEnabled","[SMEN]","[FPEN]"),
        (s,"CheckStreamingSVEEnabled","SM == 0b0","SM == 0b1"),
        (s,"ELIsInHost","0b11","0b10"),
        (s,"IsSecureEL2Enabled","0b1","0b0"),
        (s,"Halted","0b000001","0b000011"),
        (s,"SMEAccessTrap","0b010","0b001"),
        (s,"SVEAccessTrap","target_el == EL1","target_el == EL2"),
        (c,"AArch64_AdvSIMDFPAccessTrap","INT64_C(24)","INT64_C(23)"),
        (c,"EndOfInstruction","have_exception = true","have_exception = false"),
        (s,"AArch64_TakeExceptionInDebugState","EndOfInstruction()","return()"),
        (c,"AArch64_TakeException","zEndOfInstruction(","zHaveSVE("),
    ]:
        check(x in lang[k],"unused mutation "+k)
        a,b = dict(s),dict(c)
        dst = a if lang is s else b
        dst[k] = dst[k].replace(x,y)
        try:
            if k in EXTRA:
                interruption(a,b)
            else:
                paths.project(paths.Machine(False,a),paths.Machine(True,b))
        except ValueError:
            edits.append(["Sail" if lang is s else "C",k,x,y])
        else:
            raise ValueError("accepted "+k+" "+x)
    return edits


def inputs(a):
    report,parent = dims.pinned(a.effects,effects.REPORT)
    check(report["model"]==abi.dec.MODEL==native.MODEL and
          report["operands"]==base.REPORT and report["sites"]==proof.SITE_REPORT,
          "effects profile")
    _,old = dims.pinned(a.root/"execution-operands",base.REPORT)
    _,sites = dims.pinned(a.operands/"sites",proof.SITE_REPORT)
    check(all(old[k]==sites[k]==parent[k] for k in ("ExecutionRows.lean","ExecutionOperands.lean")),
          "different operand sources")
    labels = json.loads(sites["labels.json"])
    rows = json.loads(parent["calls.json"])
    check(len(rows)==176 and all(labels[i]==[k,j,t] for i,k,j,t,*_ in rows) and
          sorted({r[3] for r in rows})==json.loads(parent["targets.json"]),"wrong call sites")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    docs = [read(tree/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(tree,"new")[0]["inputs"]]
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    programs = load("\n".join(docs),model,abi.census.index(model))
    return parent,programs,harness(model)


def main():
    p = proof.parser(__doc__)
    for name in ("effects","operands","object","gmp"):
        p.add_argument("--"+name,type=Path,required=name in ("effects","operands"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    parent,(s,c,fields),driver = inputs(a)
    boundary(s,c)
    exits = interruption(s,c)
    left,right = paths.Machine(False,s),paths.Machine(True,c)
    columns,roots,counts = paths.project(left,right)
    nodes = columns[0]
    check(len(nodes)==173 and len(fields)==17 and sum(counts.values())==2146 and
          counts[paths.ROOT]==1871 and left.visited.keys()==right.visited.keys()==set(paths.HELPERS),
          "wrong path domain")
    edits = controls(s,c)
    cases = json.loads(matrix("cases"))
    expect = expected(left,cases)
    check(expect==expected(right,cases),"EL3 agreement")
    files = {k[:-5]:v.decode() for k,v in parent.items() if k.endswith(".lean")}
    files["InnerEnable"] = (proof.HERE/"InnerEnable.lean").read_text()
    files["EnableRows"] = decisions(columns,roots)
    if a.archive:
        old = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        logs,program = old["logs"],old["executable"]
        raw = read(a.archive/"el3.bin",1<<20)
    else:
        raw,program = native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,b"")
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    check(expect==raw and len(raw)==768,"EL3 outcomes")
    check(proof.validate(files,logs)==138,"proof inventory")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"el3.bin":raw,"el3.c":driver,"targets.json":parent["targets.json"],
                 "calls.json":parent["calls.json"],"graph.json":proof.serialized([nodes,roots]),
                 "fields.json":proof.serialized(fields)})
    report = dict(effects=effects.REPORT,sites=proof.SITE_REPORT,model=abi.dec.MODEL,
                  object=native.OBJECT,executable=program,runtime=digest(proof.serialized(
                      base.values.runtime(a.packet))),targets=64,calls=176,el3=24,
                  paths=counts,nodes=len(nodes),exits=exits,controls=edits,
                  bodies=[{k:digest(v.encode()) for k,v in part.items()} for part in (s,c)],
                  audited=138,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    sha = digest(data["report.json"])
    check(sha==REPORT,"different enable report "+sha)
    if a.archive:
        check({f.name for f in a.archive.iterdir()}==data.keys(),"different enable inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    print("Checked 2146 demand paths, 24 EL3 outcomes, 15 controls and 138 proof dependencies.",sha)


if __name__=="__main__":
    main()
