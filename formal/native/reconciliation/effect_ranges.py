"""Propagate bounds to machine integer narrowing visits in the effect projection."""
import argparse
from pathlib import Path
import sys
import json

import effect_graph as graph
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read

REPORT = "6705454ae2f4665eb483e510ddca46a32682d2f78fec52513e5dbc54323262b8"
IMPORTS = "import EffectRangeRows\nopen NiuePay.EffectRanges"
FALSE = ["fits (.leaf (-9223372036854775809,0)) = true",
         "fits (.node .add (.leaf (0,9223372036854775807)) (.leaf (1,1))) = true",
         "fits (.node .quo (.leaf (0,3)) (.leaf (0,2))) = true",
         "fits (.node .mul (.leaf (-9223372036854775808,0)) (.leaf (-1,0))) = true",
         "fits (.leaf (2,1)) = true"]


CONVERSIONS = proof.HERE/"conversion_trials"
CONVERSION_REPORT = "2f991bef7bbd0cdb18f9ac256444053d7c47d4ddd1a2adb3273018b7bc953c51"


def conversion(mode,patterns,*extra):
    return proof.run_checker("reconciliation/conversion_trials",[mode],[patterns,*extra])


def lean(patterns):
    return conversion("lean",proof.serialized(patterns),
                      (CONVERSIONS/"Prelude.lean.in").read_bytes(),
                      (CONVERSIONS/"Converted.lean.in").read_bytes()).decode()


def conversion_trials(patterns,library=None):
    if library is None:
        raw = conversion("trials",patterns)
    else:
        raw = conversion("check",patterns,library["sail.c"],library["sail.h"],
                         (CONVERSIONS/"convert.c.in").read_bytes())
    header,body = raw.split(b"\n",1)
    split,ends,inside,outside = json.loads(header)
    check(0<split<len(body),"conversion trial framing")
    return body[:split],body[split:],ends,inside,outside


def conversions(argv):
    """Link the LP64 conversion observer or check its pinned archive."""
    import terminal_boot as runtime
    p = argparse.ArgumentParser(description=conversions.__doc__)
    for k in ("packet","ranges","object","gmp"):
        p.add_argument("--"+k,type=Path,required=k in ("packet","ranges"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive",type=Path)
    group.add_argument("--out",type=Path)
    a = p.parse_args(argv)
    _,rows = dims.pinned(a.ranges,REPORT)
    library = runtime.library(a.packet)
    runtime.shift_runtime("patch",library["sail.c"])
    patterns = rows["patterns.json"]
    driver = (CONVERSIONS/"trial.c.in").read_bytes()
    raw,answers,endpoints,normal,outside = conversion_trials(patterns,library)
    if a.out:
        check(a.object and a.gmp,"supply --object and --gmp")
        got,exe = runtime.link(library,a.object,a.gmp.resolve(),a.clang.resolve(),driver,raw)
        check(got==answers,"native conversion mismatch")
    else:
        exe = json.loads(read(a.archive/"report.json",1<<16,CONVERSION_REPORT))["exe"]
    ids = proof.serialized([runtime.OBJECT,exe,runtime.SHIFT_BASE,REPORT])
    meta = conversion("report",patterns,ids,driver)
    print("LP64",proof.digest(meta),endpoints,"endpoints",normal,"round trips",outside,"outside")
    if a.out:
        check(a.out.parent.is_dir(),"missing conversion output directory")
    proof.publish(a,CONVERSION_REPORT,{"trial.c":driver,"inputs.txt":raw,
                                      "results.txt":answers,"report.json":meta})


def range_check(mode,data):
    raw = proof.run_checker("reconciliation/effect_bounds",[mode],[proof.serialized(data)])
    return json.loads(raw)


def inventory(packet,bodies,targets):
    tree = packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    sources = [read(tree/name,12<<20,pin).decode() for name,pin in pins]
    return range_check("inventory",[sources,[bodies[k] for k in targets]])


def projections(sigs,targets,c,names,writes):
    rows,guards = [],{}
    physical = 0
    keys = sorted(targets)
    generated = graph.projections(names,writes,[(sigs[k],c[k]) for k in keys],True)
    for k,machine in zip(keys,generated,strict=True):
        # Count parsed sites independently and check syntax object identities
        # before serialization loses aliasing information.
        nodes = [id(q[2]) for q in graph.walk(c[k])
                 if q[:2]==("call","CONVERT_OF:mach_int:sail_int")]
        check(len(nodes)==len(set(nodes)) and machine.coverage==(len(nodes),len(nodes),True),
              "unvisited cast "+k)
        physical += len(nodes)
        if not machine.narrow:
            continue
        rows.append((k,sigs[k],machine.trace,machine.normalized,targets[k],
                     machine.narrow,list(machine.assumptions.items())))
        if machine.assumptions:
            guards[k] = machine.assumptions
    return physical,rows,guards


def collect(sigs,targets,c,names,writes,labels,sites):
    physical,rows,guards = projections(sigs,targets,c,names,writes)
    check(physical==16850,"physical narrowings")
    tables = range_check("bounds",[rows,labels,sites])
    tables["guards"] = guards
    check(len(tables["controls"])==2,"two guarded tables")
    formals = tables["formals"]
    check(len(formals)==721 and len(set(x[0] for x in formals))==662,"producer inventory")
    return tables


def main():
    a = proof.options(__doc__,["packet","arm","inner","values","runtime"])
    _,r = dims.pinned(a.runtime,graph.RUNTIME_REPORT)
    _,v = dims.pinned(a.values,graph.VALUE_REPORT)
    _,join = dims.pinned(a.inner/"join",proof.JOIN_REPORT)
    targets = json.loads(v["targets.json"])
    sigs,labels,texts,bodies = graph.inputs(a)
    check(inventory(a.packet,bodies,targets)==16850,
          "raw narrowing count")
    _,c,names,writes,_ = graph.parse(sigs,texts,bodies)
    tables = collect(sigs,targets,c,names,writes,labels,json.loads(join["sites.json"]))
    visits = sum(map(len,tables["operands"].values()))
    report = dict(values=graph.VALUE_REPORT,runtime=graph.RUNTIME_REPORT,join=proof.JOIN_REPORT,
                  targets=len(tables["operands"]),visits=visits,patterns=len(tables["patterns"]),
                  missing=len(tables["missing"]),producerPositions=len(tables["formals"]))
    print(report,flush=True)
    check((report["targets"],visits)==(2146,16854) and not tables["missing"],
          "incomplete narrowings "+str(tables["missing"][:10]))
    files = {k:r[k+".lean"].decode() for k in ("EffectProgram","EffectRuntime")}
    files["EffectRanges"] = (proof.HERE/"EffectRanges.lean").read_text()
    files["EffectRangeRows"] = lean(tables["patterns"])
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


if __name__=="__main__":
    if sys.argv[1:2]==["--conversion"]:
        conversions(sys.argv[2:])
    else:
        main()
