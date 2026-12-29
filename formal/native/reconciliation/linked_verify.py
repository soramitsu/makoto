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
    from . import adaptive_caller, residual_verify as projected
else:
    import adaptive_caller
    import residual_verify as projected

require = projected.require
HERE = Path(__file__).resolve().parent
PARALLEL = ("selector", "stores", "physical", "mach")
FINAL = ("tail", "publication", "driver", "flow")
PRINTS = {name: spec for group in PARALLEL + FINAL
          for name, spec in projected.CATALOG[group].items()}


def groups(words, image):
    """Compile independent projections before the joint caller and store theorems."""
    raw = projected.batch_bytes(words)
    templates = projected.TOOLS / "templates"
    inputs = {key: (HERE / (key + ".lean")).read_text() for key in (
        "ResidualMachine", "ResidualRegular", "ResidualEntry", "ResidualCheckedMachine",
        "ResidualPhysicalStep")}
    for key in ("ResidualPublicationJump", "ResidualStoresCuts"):
        inputs[key] = (templates / (key + ".lean.in")).read_text()
    result = projected.render("combined", raw, projected.BLOCKS,
                              (projected.TOOLS / "stores.json").read_bytes(),
                              json.dumps(inputs, ensure_ascii=False).encode())
    generated = {k: v.encode() for k, v in json.loads(result).items()}
    with image.open("rb") as stream:
        data = stream.read(0x84001)
    info, generated["LinkedMachImage"] = projected.image_source(data, words)

    # Keep the independent caller decoder in its own namespace. Both readers
    # receive literals from the exact same image snapshot.
    def code(name, count):
        start = info[name] - 0x100000000
        return data[start:start + count*4]

    current = adaptive_caller.Caller(info["first"], info["adapter"], info["batch"], info["panic"],
                                     code("first", 281), code("adapter", 77))
    generated["LinkedClosureReader"] = adaptive_caller.lean_source(
        {adaptive_caller.AFTER: current}, reader_only=True)
    modules = projected.sources(PRINTS, generated)
    parallel = tuple({k: modules[k] for k in projected.CATALOG[group]} for group in PARALLEL)
    tail = {k: modules[k] for group in FINAL for k in projected.CATALOG[group]}
    names = [name for group in (*parallel, tail) for name in group]
    require(names == list(PRINTS) and not set(names).intersection(projected.PRINTS),
            "inconsistent call proof inventory")
    return parallel, tail, info


def report(out, prev, words, checks, image):
    """Require one exact linked symbol throughout all projections."""
    require(sha256(struct.pack("<989I", *words)).hexdigest() == prev["batch"],
            "batch changed during proof")
    parallel, tail, info = groups(words, image)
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
        linked_image=info,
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
    parallel, tail, _ = groups(words, image)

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
