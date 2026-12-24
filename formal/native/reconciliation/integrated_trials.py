"""Replay all previously qualified execution families against the joint object."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import effect_a32 as a32
import effect_conversion_trials as convert
import effect_predicate as predicate
import effect_predicate_trials as predicates
import effect_remaining as remaining
import effect_remaining_trials as other
import effect_search as search
import effect_vector_trials as vector
import inner_effects as count
import integrated_build as build
from open_operands import abi, check, dims, read
from operand_proofs import digest, serialized

REPORT = "ccdbdfaf031df391f33ec733774bd873c4e69dc8074409043f87104692d5dcf5"


def suites(args,model):
    # Regenerate both the input and the expected stream. The earlier
    # observation must also match. Store one shared copy in the parent.
    root = args.effects
    _,data = dims.pinned(args.inner/"effects",count.REPORT)
    rows = json.loads(data["rows.json"])
    calls = json.loads(data["calls.json"])
    driver = count.trials.harness(model,rows,calls)
    raw,expected,groups = count.trials.cases(rows,json.loads(data["counts.json"]))
    count.trials.checked_traps(data["traps.bin"])
    check(expected==data["observed.bin"] and driver==data["effects.c"],"count observations")
    yield "count",driver,raw,data["traps.bin"]+expected,dict(enabled=sum(groups.values()),disabled=len(rows))

    for name,lib,fn in (("vector",vector.proof,vector),("predicate",predicate,predicates),
                        ("remaining",remaining,other)):
        _,data = dims.pinned(root/name,lib.REPORT)
        rows = json.loads(data["rows.json"])
        driver = fn.harness(model,rows)
        raw,expected,labels = fn.records(rows)
        if name=="vector":
            _,data = dims.pinned(root/"vector-native",vector.REPORT)
            denied = data["traps.bin"]
            vector.verify(denied,data["observed.bin"],expected,labels)
        else:
            denied = data["denied.bin"]
            lib.verify(labels,expected,data["observed.bin"],denied)
        check(driver==data["driver.c"],"different driver "+name)
        yield name,driver,raw,denied+expected,dict(enabled=len(labels),disabled=len(rows))

    _,data = dims.pinned(root/"search",search.REPORT)
    _,sigs = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    sig = json.loads(sigs["signatures.json"])[search.TARGET]
    names = {"dn":"d","v":"g"}
    row = dict(target=search.TARGET,domain={names.get(k,k):v for k,v in sig["finite"].items()},
               parameters=[[names.get(k,k),*tail] for k,*tail in sig["parameters"]])
    driver = predicates.harness(model,[row])
    raw,expected,_ = search.records(sig["finite"])
    observed = data["observed.bin"]
    check(driver==data["driver.c"] and observed[672:]==expected and
          observed[:336]==observed[336:672] and observed[:16]==search.struct.pack("<QQ",1,0x66000000),
          "search results")
    yield "search",driver,raw,observed,dict(enabled=5120,disabled=1)

    _,data = dims.pinned(root/"a32",a32.REPORT)
    rows = json.loads(data["rows.json"])
    driver = a32.trials.harness(model,rows)
    raw,expected,results,details = a32.trials.cases(rows,True)
    check(data["trial.c"]==driver and results=={"normal":77680,"pc":448,"blocked":28},"A32 domain")
    a32.trials.compare(data["clamped.bin"],expected,details)
    yield "a32",driver,raw,expected,dict(results)

    _,data = dims.pinned(root/"ranges",convert.ranges.REPORT)
    raw,expected,_,inside,outside = convert.trials(json.loads(data["patterns.json"]))
    yield "lp64",convert.DRIVER,raw,expected,dict(inside=inside,outside=outside)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","effects","inner","build","gmp"):
        p.add_argument("--"+name,type=Path,required=name not in ("build","gmp"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    model,files,_ = build.inputs(a.packet,a.arm)
    if a.out:
        check(a.build and a.gmp,"need --build and --gmp")
        build.verify_folder(a.build,model,files)
        obj = read(a.build/"armv9.o",128<<20,build.OBJECT)
    else:
        saved = json.loads(read(a.archive/"report.json",1<<20,REPORT))
    trials = {}
    for name,driver,raw,expected,coverage in suites(a,model):
        if a.out:
            with TemporaryDirectory() as td:
                exe = build.link(Path(td),a.gmp,driver,obj,files)
                binary = digest(exe.read_bytes())
                run = subprocess.run([exe],input=raw,capture_output=True,timeout=240,check=True,cwd=td)
                check(run.stdout==expected and not run.stderr,"wrong native "+name)
        else:
            binary = saved["trials"][name]["binary"]
        trials[name] = dict(driver=digest(driver),input=digest(raw),output=digest(expected),
                            binary=binary,coverage=coverage,bytes=len(expected))
        print(name,coverage,flush=True)
    report = serialized(dict(build=build.REPORT,model=build.MODEL,object=build.OBJECT,
                             runtime=build.RUNTIME,trials=trials))
    print("Integrated trials",digest(report))
    check(digest(report)==REPORT,"different trial report")
    if a.out:
        a.out.mkdir()
        (a.out/"report.json").write_bytes(report)
    else:
        check(list(a.archive.iterdir())==[a.archive/"report.json"] and
              read(a.archive/"report.json",1<<20)==report,"trial archive drift")


if __name__=="__main__":
    main()
