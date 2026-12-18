#!/usr/bin/env python3
"""Rebuild the bounded destructor proofs from a trusted checkout.

The --archive argument is the extracted bridge qualification. Only data
is read from the archive. Supply a fresh boundary_probe.py project
image, a trusted Lean 4.30.0 bin directory and a new output directory.
"""
import argparse
from pathlib import Path

if __package__:
    from . import lifetime_image, bridge_verify as previous
else:
    import lifetime_image
    import bridge_verify as previous

HERE = Path(__file__).resolve().parent
require, verify, encoded = previous.require, previous.verify, previous.encoded
base = previous.base
NS = previous.NS.removesuffix(".Bridge") + ".Lifetime"
PRINTS = {
    "LifetimeImage": (NS + ".Image", "matched frames linked decoded calls tail imported"),
    "LifetimeStack": (NS + ".Stack", "entered position outside saved reloaded"),
    "LifetimeFrame": (NS + ".Stack", "setup exits direct"),
    "LifetimeOrder": (NS, "owner step stable full capacity distinct unique exhausted"),
    "LifetimeMemory": (NS, "Input.inside started Live.headers reads next"),
    "LifetimeExternal": (NS, "registers pc memory effect adversary possible frame payload"),
    "LifetimeField": (NS, "checked Field.skip Field.member Field.linked"),
    "LifetimeCalls": (NS, "transferred visited walked"),
    "LifetimeTail": (NS, "popped tail finished"),
    "LifetimeRun": (NS, "executed exactTrace stressed"),
    "LifetimeStores": (NS, "encodings issued contents intact untouched readback comparison"),
    "LifetimeReturn": (NS, "linked ready preserved returned released"),
    "LifetimeProgram": (NS, "continued cleanup path million"),
    "LifetimeFailureImage": (NS + ".Failure", "matched frames linked"),
    "LifetimeFailureStores": (NS + ".Failure", "destination published outside intact marked rejected ledger"),
    "LifetimeFailurePrefix": (NS + ".Failure", "held position prepared word"),
    "LifetimeFailureCleanup": (NS + ".Failure", "routed cleaned early before error balance"),
    "LifetimeFailureExit": (NS + ".Failure", "loads restored"),
    "LifetimeFailureProgram": (NS + ".Failure", "failed"),
    "LifetimeFailureFrame": (NS + ".Failure", "slots target bank denied"),
    "LifetimeOutput": (NS, "outside footprint"),
    "LifetimeFailureCaller": (NS + ".Failure", "loadsError observed"),
}


def separate_rebuild(archive, rebuilt):
    """Refuse accidental self-comparisons, including through a directory alias."""
    require(not rebuilt.resolve().is_relative_to(archive.resolve()),
            "supply a trusted rebuild outside the archive")


def generate(image):
    return base.caller.sources(PRINTS, {}), lifetime_image.check(image)


def report(bridge, out, modules, machine):
    before = verify.inventory(bridge / "proof")
    files = verify.inventory(out)
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(before), "lifetime shadows previous proof")
    require(files.keys() - {"lifetime-report.json"} == local | before.keys(), "lifetime proof inventory")
    for path, sha in before.items():
        require(files[path] == sha, "changed inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"bridge_report_sha256": files["bridge-report.json"],
            "modules": results, "machine": machine}


def extend(bridge, image, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(bridge / "proof"), "different bridge rebuild")
    modules, machine = generate(image)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(bridge, out, modules, machine)
    (out / "lifetime-report.json").write_bytes(encoded(result))
    return result


def build(bridge, image, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a new proof directory")
    previous.build(bridge / "push", image, out, lean_bin, jobs, objdump)
    return extend(bridge, image, out, lean_bin, jobs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "image", "output", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    p.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = p.parse_args()
    r = build(args.archive, args.image, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(r["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in r["modules"].values()))
