#!/usr/bin/env python3
"""Exercise the two explicitly repaired wrapper sites in a full model build.

Use the same initial state, monitor and independent trace checker as the
Sail regeneration run. Leave the compiler output and its identity intact.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import regenerate_sail
import regenerated_run as native
import top_correction as correction
import top_control

check, digest = native.check, native.digest


def build(packet, work, gmp):
    raw = native.load_model(packet/"toolchain/arm-v9.4-a/armv9.c", True)
    span = top_control.c_index(raw)["z"+correction.NAME]
    model, patch = correction.emission(raw,span)
    regenerate_sail.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    inputs = native.prepare(work,model,work/"lib",True,True)
    old = json.loads((packet/"native/continuous/build.json").read_bytes())["inputs"]
    check(old["armv9.c"] == native.NEW_MODEL and inputs == {**old,"armv9.c":correction.DERIVED},
          "unexpected adapter or runtime difference")
    print("Compiling full derived model",correction.DERIVED,flush=True)
    native.compile_model(work,gmp)
    program = native.link(work,gmp,True)
    return program,dict(inputs=inputs,patch=digest(patch.encode()),
                        object_sha256=digest((work/"armv9.o").read_bytes()),
                        executable_sha256=digest(program.read_bytes()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",required=True,type=Path)
    p.add_argument("--evidence",required=True,type=Path)
    p.add_argument("--gmp",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args = p.parse_args()
    machine = args.evidence/"niuepay-machine"
    original = machine/"continuous"
    target = (args.out or args.archive).resolve()
    with TemporaryDirectory(prefix="dispatch-corrected-") as tmp, ThreadPoolExecutor(1) as pool:
        if args.out:
            target.mkdir()
            task = pool.submit(build,args.packet,Path(tmp).resolve(),args.gmp.resolve(strict=True))
        trial = native.split.propose(args.evidence)
        prior = native.reference(trial,original)
        if args.out:
            program, inputs = task.result()
            native.whole.write(target/"build.json",inputs)
            print("Continuous execution from reset",flush=True)
            native.execute(program,trial,target/"run","continuous",1)
    result = native.verify(trial,prior,original,machine/"retail-steps",target/"run","continuous",True)
    expected = json.loads((args.packet/"native/continuous/report.json").read_bytes())
    check(native.versions(True) | result == expected, "different genuine and derived observations")
    report = {**expected,"profile":"corrected","model_sha256":correction.DERIVED,
              "parent_sha256":native.NEW_MODEL}
    if args.out:
        native.whole.write(target/"report.json",report)
    else:
        check(json.loads((target/"report.json").read_bytes()) == report, "different recorded run")
    print("Derived model and genuine emission agree on",report["steps"],"steps and",
          report["packet_bytes"],"instruction bytes. Final PC",hex(report["final_pc"]))


if __name__ == "__main__":
    main()
