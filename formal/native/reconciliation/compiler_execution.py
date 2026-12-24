"""Qualify fresh Arm translations from local Sail builds on the same inputs.

Run only on trusted, locally generated source. No model is patched here.
The short reset trials and uninterrupted retail run use separate entry
drivers and the very same Arm object file.
"""
import argparse
import json
from pathlib import Path

import regenerate_sail as gen
import runtime_reads
import thumb_variant

check, digest = gen.pin.check, gen.digest
SOURCE = "d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f"


def certify(packet, build, tests, profile):
    check(profile in ("fixed","no-fold"),"unrecognized compiler profile")
    old = json.loads(gen.pin.read(packet/"toolchain/inputs.json",1<<20,SOURCE))
    raw = (build/"inputs.json").read_bytes()
    new = json.loads(raw)
    runs = json.loads(gen.pin.read(tests/"report.json",1<<20,runtime_reads.PIN))
    key = "stock-no-fold" if profile=="no-fold" else "fixed"
    flags = gen.recipe(old["arm"],no_constant_fold=profile=="no-fold")
    recorded = runs["reports"][key]
    check(new == {**old,"command":flags,"version":new["version"],"tools":recorded["tools"]} and
          new["version"].startswith("Sail 0.19.0 ") and new["empty_initial_cache"] and
          new["tools"]["z3"] == old["tools"]["z3"], "different recipe or inputs")
    if key == "stock-no-fold":
        check(new["tools"]==old["tools"],"different stock tools")
    meta = json.loads((build/"generation.json").read_bytes())
    code = build/"arm-v9.4-a/c/armv9.c"
    check(meta == dict(inputs_sha256=digest(raw),build_log_sha256=gen.file_sha(build/"build.log"),
                       output_bytes=code.stat().st_size,output_sha256=gen.file_sha(code)),
          "different generation ledger")
    return code,meta["output_sha256"]


def verify(packet, evidence, run):
    import regenerated_run as native
    machine = evidence/"niuepay-machine"
    original = machine/"continuous"
    trial = native.split.propose(evidence)
    prior = native.reference(trial,original)
    stats = native.verify(trial,prior,original,machine/"retail-steps",run,"continuous",True)
    expected = json.loads((packet/"native/continuous/report.json").read_bytes())
    check((native.versions(True) | stats) == expected,"different observations")
    return stats


def build_and_run(args):
    import regenerated_run as native
    path,identity = certify(args.packet,args.build,args.tests,args.profile)
    target = args.out.resolve()
    target.mkdir()
    work = target/"native"
    work.mkdir()
    code = path.read_bytes()
    check(identity==digest(code),"model changed")
    gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    files = native.prepare(work,code,work/"lib",True,True)
    old = json.loads((args.packet/"native/continuous/build.json").read_bytes())["inputs"]
    check(files=={**old,"armv9.c":identity},"different header or observer inputs")
    gmp = args.gmp.resolve(strict=True)
    print("Compiling",identity,flush=True)
    native.compile_model(work,gmp)
    obj = work/"armv9.o"
    program = native.link(work,gmp,True)
    proof = dict(inputs=files,object_sha256=gen.file_sha(obj),executable_sha256=gen.file_sha(program))
    gen.write(target/"build.json",proof)
    reset = thumb_variant.record(work/"armv9.c",obj,work/"lib",gmp,"/usr/bin/clang",target/"thumb")
    print("Reset observations",reset,flush=True)
    if args.evidence:
        trial = native.split.propose(args.evidence)
        print("Continuous execution",flush=True)
        native.execute(program,trial,target/"run","continuous",1)
        result = verify(args.packet,args.evidence,target/"run")
        gen.write(target/"report.json",dict(**result,profile=args.profile,model_sha256=identity))
        print("Matched",result["steps"],"retired steps and",result["packet_bytes"],"bytes.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","build","gmp","out","tests"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--profile",choices=("fixed","no-fold"),required=True)
    p.add_argument("--evidence",type=Path,help="supply the retail evidence root for a continuous run too")
    build_and_run(p.parse_args())


if __name__=="__main__":
    main()
