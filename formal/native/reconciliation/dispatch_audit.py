#!/usr/bin/env python3
"""Rebuild and replay complete Arm instruction dispatch against the Sail 0.19 packet."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import dispatch_c
import dispatch_checks
import dispatch_probe
import dispatch_proof
import dispatch_source
import top_control
import top_correction

HERE = Path(__file__).resolve().parent
digest, check, pin = dispatch_probe.digest, dispatch_source.check, dispatch_source.pin
MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
REPORT = "a167b4995bd866a06ffaf3565e002a376090b84dd0f39b94160a980b3d7521f0"
LIBRARY = ("SailFields", "Dispatch", "DispatchExceptions", "TopControl", "TopPaths", "DispatchLink",
           "TopRepair", "TopDepth", "DispatchRepaired")


def extract(packet):
    root = packet/"inputs/new/arm-v9.4-a"
    path = packet/"toolchain/arm-v9.4-a/armv9.c"
    model = pin.read(path, 512 << 20, MODEL)
    src = dispatch_source.read(root)
    gen = dispatch_c.read(model)
    stats = dispatch_checks.compare(src, gen)
    controls = dispatch_checks.mutations(src, gen, root)
    files = dispatch_proof.modules(src, gen)
    files["DispatchClassification"] = dispatch_proof.classification(src[0])
    s,c,_ = top_control.inputs(root, path)
    programs,_ = top_control.lower_all(s,c)
    files["TopWrappers"],_ = top_control.module(programs)
    spans = top_control.c_index(model)
    key = "z"+top_correction.NAME
    derived, patch = top_correction.emission(model,spans[key])
    fixed = {}
    for name in top_control.PROCS:
        code = top_correction.replace(c[name]) if name == top_correction.NAME else c[name]
        fixed[name],_ = top_control.lower(name,code,True)
        check(fixed[name] == top_correction.exposed(programs[0][name]), "wrong correction")
    files["TopCorrected"],_ = top_correction.proof(fixed,top_control.Trees,top_control.PROCS)
    for name in LIBRARY:
        files[name] = pin.read(HERE/(name+".lean"), 1 << 20).decode()
    check(len(files) == 78, "unexpected module count")
    result = dict(model=MODEL, corrected=digest(derived), patch=digest(patch.encode()),
                  inputs=pin.ARM["new"][2], dispatch=stats, controls=controls,
                  modules={k:digest(v.encode()) for k,v in files.items()})
    return model, src, gen, files, result


def replay(files, work, lean, jobs):
    work.mkdir()
    for name, text in files.items():
        (work/(name+".lean")).write_text(text)
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    version = subprocess.check_output([lean/"lean","--version"],env=env,text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    def build(name):
        def run(cmd):
            cp = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
            if cp.returncode or "sorryAx" in cp.stdout or "ofReduceBool" in cp.stdout:
                raise ValueError(f"failed {name}\n{cp.stdout[-3000:]}")
            return cp.stdout
        raw = run([lean/"lean", "-j1", "-s131072", "-DwarningAsError=true", "-o",
                   name+".olean", name+".lean"])
        run([lean/"leanchecker", name])
        return name, raw

    imports = {k:set(re.findall(r"^import (\w+)$",txt,re.M))-{"Init","Std"} for k,txt in files.items()}
    reports = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(reports) < len(files):
            ready = sorted(k for k, deps in imports.items() if k not in reports and deps <= reports.keys())
            check(ready, "cyclic or missing import")
            for name, log in pool.map(build,ready):
                reports[name] = log
                print(f"{len(reports)}/{len(files)} {name}",flush=True)
    return reports


def verified(files, reports):
    check(reports.keys() == files.keys(), "wrong proof log inventory")
    count = 0
    for name, source in files.items():
        expected = re.findall(r"^#print axioms (\w+)$",source,re.M)
        lines = reports[name].splitlines()
        check(len(lines) == len(expected), "missing audit output "+name)
        for theorem, line in zip(expected,lines,strict=True):
            m = re.fullmatch(r"'NiuePay\.\w+\.(\w+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[([^]]*)\])",line)
            check(m and m[1] == theorem and (not m[2] or set(m[2].split(", ")) <=
                  {"propext", "Classical.choice", "Quot.sound"}), "unexpected assumptions "+line)
            count += 1
    return count


def record(model,src,gen,files,stats,reports,probe):
    check(probe["missing_handlers"] == stats["dispatch"]["forced"] and
          probe["reached"] == dict(call=3913, U=19, C=26) and probe["runs"] == 164361 and
          probe["harness"] == digest(dispatch_probe.harness(model,gen[4],src[0])), "C probe coverage")
    requests, responses, expected = dispatch_probe.expected(src,gen[3])
    check(probe == dict(expected, harness=probe["harness"], requests=digest(requests),
                        responses=digest(responses)), "probe cases or outputs changed")
    return {**stats,"audited":verified(files,reports),"reports":reports,"probe":probe}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--jobs",type=int,default=2)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out",type=Path, help="fresh proof and native run, in a new folder")
    dest.add_argument("--archive",type=Path, help="re-extract inputs and validate earlier data only")
    args = p.parse_args()
    model,src,gen,files,stats = extract(args.packet)
    if args.out:
        check(args.lean_bin and args.gmp and args.jobs > 0, "supply --lean-bin and --gmp")
        with TemporaryDirectory(prefix="dispatch-") as tmp:
            work = Path(tmp).resolve()
            probe = dispatch_probe.run(args.packet,work,args.gmp.resolve(),model,src,gen)
            reports = replay(files,work/"proof",args.lean_bin.resolve(),args.jobs)
        result = record(model,src,gen,files,stats,reports,probe)
        args.out.mkdir()
        for name,text in files.items():
            (args.out/(name+".lean")).write_text(text)
        (args.out/"report.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
        print("Fresh Lean, leanchecker and native replay passed.")
    else:
        old = json.loads(pin.read(args.archive/"report.json",1 << 20,REPORT))
        for name,text in files.items():
            check(pin.read(args.archive/(name+".lean"),2 << 20) == text.encode(), "different input "+name)
        result = record(model,src,gen,files,stats,old["reports"],old["probe"])
        check(old == result, "different proof inventory")
        print("Prior report and inputs matched. No compilers invoked.")
    print(len(files),"modules,",result["audited"],"audited results,",result["probe"]["runs"],"native cases")


if __name__ == "__main__":
    main()
