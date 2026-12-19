#!/usr/bin/env python3
"""Rebuild the linked ARM64 proofs and byte-level call theorem from source.

Use a fresh output directory. This runs the Lean kernel and leanchecker
over locally generated modules. The command does not execute an archived
image or import any archived Lean objects. For the compiler, caller,
link and path checks use payment_verify.py --direct OUTPUT.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import struct

if __package__:
    from . import linked_flow, linked_macho, residual_publication, residual_driver
    from . import residual_verify as projected, residual_physical, residual_stores, selector_isa
else:
    import linked_flow
    import linked_macho
    import residual_publication
    import residual_driver
    import residual_verify as projected
    import residual_physical
    import residual_stores
    import selector_isa

require = projected.require
HERE = Path(__file__).resolve().parent
TAIL = {
    "ResidualArguments": ("A64.Residual.Arguments", "arguments stable"),
    "ResidualLocations": ("A64.Residual.Arguments", "placement"),
    "ResidualCarry": ("A64.Residual.Chain", "carry compose"),
    "ResidualExecution": ("A64.Residual.Execution", "fromBytes batch"),
    "ResidualCall": ("A64.Residual.Execution", "same linked"),
    "ResidualChain": ("A64.Residual.Chain", "one linkedChunks"),
}
PRINTS = {**selector_isa.PRINTS, **selector_isa.CONTROLS, **residual_stores.PRINTS,
          **residual_physical.PRINTS, **linked_macho.PRINTS, **TAIL,
          **residual_publication.PRINTS, **residual_driver.PRINTS, **linked_flow.PRINTS}


def groups(words, image):
    """Compile independent projections before the joint caller and store theorems."""
    selector = {**selector_isa.modules(words), **selector_isa.controls(words)}
    stores = residual_stores.modules(words)
    physical = residual_physical.modules(words)
    tail = {name: (HERE / (name + ".lean")).read_bytes() for name in TAIL}
    parallel = (selector, stores, physical, linked_macho.modules(image, words))
    final = (tail, residual_publication.modules(words), residual_driver.modules(words), linked_flow.modules(words, image))
    names = [name for group in (*parallel, *final) for name in group]
    require(names == list(PRINTS) and not set(names).intersection(projected.PRINTS),
            "inconsistent call proof inventory")
    return parallel, {k: v for group in final for k, v in group.items()}


def report(out, prev, words, checks, image):
    """Require one exact linked symbol throughout all projections."""
    require(sha256(struct.pack("<989I", *words)).hexdigest() == prev["batch"],
            "batch changed during proof")
    parallel, tail = groups(words, image)
    sources = {k: v for group in (*parallel, tail) for k, v in group.items()}
    require(set(checks) == set(sources), "missing call proofs")
    for name, data in sources.items():
        require((out / (name + ".lean")).read_bytes() == data and
                checks[name]["sha256"] == sha256(data).hexdigest(), "changed module " + name)
        require(checks[name]["theorems"] == projected.selector.count_verify.checked(name, out, prints=PRINTS),
                "changed evidence " + name)
    result = {k: prev[k] for k in ("batch", "variant", "ofuda", "coverage", "lean")}
    result.update(
        delta_core=json.loads((out / "adaptive-induction.json").read_bytes())["delta_core"],
        projection_sha256=projected.av.mixes.digest(out / "residual.json"),
        total_modules=prev["total_modules"] + len(checks),
        total_reports=prev["total_reports"] + sum(len(c["theorems"]) for c in checks.values()),
        modules=checks,
        linked_image=linked_macho.report(image, words),
        scope="timed closure through adapter, batch, publication and tuple or assertion handler entry",
        assumptions=["Core projection, file-to-literal conversion and specialized ISA semantics",
                     "Rust ABI and vector layout, separated initialized inputs and writable output",
                     "private stack, stable memory, no faults or concurrent observation of stores"],
        separate=["compiler and locked rebuild, relinks, measured caller and RUP path replay",
                  "native proof bootstrap, timing, assertion handler, loader and OS"])
    (out / "linked.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


def build(machine, archive, image, out, lean_bin, *, schedule="residual"):
    prev = projected.build(machine, archive, image, out, lean_bin, schedule=schedule)
    raw = projected.av.arm.linked(image)
    require(sha256(raw).hexdigest() == prev["batch"], "linked symbol changed")
    words = struct.unpack("<989I", raw)
    parallel, tail = groups(words, image)

    def check(group):
        lean, proofs = projected.prove(group, out, lean_bin, prints=PRINTS)
        require(lean == prev["lean"], "Lean changed during verification")
        return proofs

    checks = {}
    with ThreadPoolExecutor(max_workers=len(parallel)) as pool:
        for proofs in pool.map(check, parallel):
            checks.update(proofs)
    checks.update(check(tail))
    return report(out, prev, words, checks, image)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("machine", "archive", "image", "output", "lean-bin"):
        parser.add_argument("--" + name, required=True, type=Path)
    variant = parser.add_mutually_exclusive_group()
    for name in ("leading", "collected"):
        variant.add_argument("--" + name, action="store_const", dest="schedule", const=name)
    parser.set_defaults(schedule="residual")
    args = parser.parse_args()
    result = build(args.machine, args.archive, args.image, args.output, args.lean_bin,
                   schedule=args.schedule)
    print("Linked batch", result["batch"])
    print("Checked modules", result["total_modules"], "dependency reports", result["total_reports"])
    print("Call evidence and assumptions in", args.output / "linked.json")


if __name__ == "__main__":
    main()
