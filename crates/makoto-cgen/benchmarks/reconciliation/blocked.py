#!/usr/bin/env python3
"""Opt-in ARM64 grouping pass for the pinned Makoto reconciliation release.

Bind the complete emitted C before specialization. Keep all scalar functions
as emitted, including the checked suffix. This is a separate backend trial.
The source Ofuda alone does not qualify the added C or its machine code.
"""
import argparse
from hashlib import sha256
import json
from math import isfinite
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import collected
import order_gate

matched = collected.matched
require = matched.require
HERE = Path(__file__).resolve().parent
SHORT = "22376febd1da629fd9247640c5f3591c03f9e3c8e35d24a6d197c6f4cef23814"
CHAIN = "f64bd79044fdaa23181b7fc7f4b5566fda343d8e1c47e4facb594387354c872d"
BUILD = matched.Build(
    source="c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29",
    obj="1e3c0a8aebb40489160e4dd2378d9af81560c05340c88843e95dd9a56ca0e96d",
    batch=dict(edge=SHORT, threshold=SHORT, slices=SHORT, chain=CHAIN),
    rust={
        "slices": "33e8f46e22dae499a1fcae832635998f09d51731ded88809836bae92f71cf550",
        "chain": "8f3aec809a6cbe9f0454a175dae93fc1f0e8af638d24f00248f7881762a1aba8",
    },
    text={
        "edge": "ea2f50cb2d818f0c7e8eaf44d6968ed394b068ad2b4ba2b9a9f7d8f881343090",
        "threshold": "3bb29bd161d56098efbc5712a730dcaac16736ca1da86f640c1423db8bcc6df3",
        "slices": "95ab82ffdddcbb24ea1e43c5c05578cd04afb07a7a061ef382edad4377c48d44",
        "chain": "927d787cb1d3115c8d1b633e31535abbf69246fc3b69884a05d69211a24ad9cd",
    },
)


def read_regular(path, reason):
    """Read a regular file of at most 64 KiB. Refuse a link or a longer file."""
    try:
        return matched.mixes.native("path_controls", "file", path, "65536")
    except ValueError as exc:
        raise ValueError(reason) from exc


def specialize(original):
    require(sha256(original).hexdigest() == collected.BUILD.source, "unexpected Makoto release")
    entry = b'__attribute__((visibility("default"))) mk_s3 makoto_'
    require(original.count(entry) == 1, "ambiguous batch entry")
    hook = original.index(entry)
    start = original.index(b"    return mk_fn7(v0,", hook)
    end = original.index(b"\n}", start)
    fast = (HERE / "blocked.h").read_bytes()
    call = b"    return vector_batch(v0,v1,v2,v3,v4,v5,v6,v7,v8);"
    unit = original[:hook] + fast + b"\n" + original[hook:start] + call + original[end:]
    require(sha256(unit).hexdigest() == BUILD.source, "changed specialization")
    return unit


def kernel(evidence):
    path = evidence / "niuepay-machine/collected/kernel.c"
    return specialize(read_regular(path, "invalid emitted C"))


def sanitize(evidence):
    with TemporaryDirectory() as scratch:
        folder = Path(scratch)
        check = (HERE / "blocked_differential.c").read_bytes()
        (folder / "compare.c").write_bytes(kernel(evidence) + check)
        subprocess.run(["clang", "-std=c11", "-O2", "-fwrapv", "-fno-strict-aliasing",
                        "-fno-builtin", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        "compare.c", "-o", "compare"], cwd=folder, check=True)
        result = subprocess.check_output(["./compare"], cwd=folder)
        require(result == b"79832 scalar and grouped cases matched\n", "incomplete differential")
        return dict(matched=79832, source=BUILD.source, test_sha256=sha256(check).hexdigest())


def rust_control(before, after, kind):
    """Compare retained links without executing either image."""
    driver = HERE.parents[3] / "formal/native/reconciliation/vector_control.sh"
    tools = dict(os.environ, **{key: matched.mixes.native("--path", name).decode().strip() for key, name in (
        ("IMAGE", "image"), ("IMAGE_FIELDS", "image_fields"), ("VECTOR_CHECKS", "vector_checks"))})
    result = subprocess.run(["sh", driver, "--kind", kind, "--before", before, "--after", after],
                            capture_output=True, env=tools)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid Rust control")
    return json.loads(result.stdout)


def compare(evidence, study, *, prior_windows=None):
    """Recheck signed reference loops, both public entries and scalar targets."""
    source = kernel(evidence)
    roots = [study, study.with_name(study.name+"-rebuild")]
    result = order_gate.replay(*roots, build=BUILD, prior_windows=prior_windows)
    controls = []
    for root, build in zip(roots, result["builds"], strict=True):
        control = {}
        for kind in ("slices", "chain"):
            before = evidence / "niuepay-collected" / kind / "measure"
            after = root / kind / "measure"
            require(read_regular(root/kind/"kernel.c", "invalid grouped C") == source,
                    "different grouped source")
            require(int(matched.mixes.batch("frame", after)) == 1088, "unexpected nested frames")
            audit = rust_control(before, after, kind)
            require(audit["after"]["image_sha256"] == build["images"][kind]
                    and audit["after"]["rust_sha256"] == BUILD.rust[kind],
                    "unbound Rust comparison")
            control[kind] = audit
        controls.append(control)
    return dict(result, controls=controls, source=BUILD.source, obj=BUILD.obj)


def consistent(study):
    """Require the original joint gate and both clock orders in every block."""
    if (study["samples"], study["pairs"], study["joint"], len(study["blocks"])) != (120, 4320, 36, 36):
        return False
    for block in study["blocks"].values():
        if not (block["pooled"] and block["balanced"] and block["cpu_balanced"]):
            return False
        for clock in ("wall", "cpu"):
            for order in ("makoto_first", "rust_first"):
                speedup = block["diagnostic"][clock][order]
                if not isfinite(speedup) or speedup <= 1:
                    return False
    return True


def repeat_fresh(source, dest, images):
    """Re-time only the two drivers just built and checked in this invocation."""
    dest.mkdir(mode=0o700)
    for kind in BUILD.text:
        folder = dest/kind
        folder.mkdir()
        files = [*matched.inputs(kind, BUILD), "measure"]
        if kind in ("edge", "threshold"):
            files.append("checks.log" if kind == "edge" else "snapshots.csv")
        for name in files:
            path = source/kind/name
            require(path.is_file() and not path.is_symlink(), "unexpected repeat input")
            shutil.copy2(path, folder/name)
        current = matched.image(folder, BUILD)
        if kind in BUILD.rust:
            require(current == images[kind], "changed timed driver")
            subprocess.run(["codesign", "--verify", "--strict", folder/"measure"], check=True)
    matched.boundaries(dest, BUILD)
    matched.collect(dest, BUILD, samples=order_gate.STANDARD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--emit", metavar="NEW_C", type=Path)
    action.add_argument("--measure", metavar="NEW_STUDY", type=Path)
    action.add_argument("--replay", metavar="STUDY", type=Path)
    action.add_argument("--sanitize", action="store_true")
    parser.add_argument("--repeat", action="store_true",
                        help="include a second complete study on the same two binaries")
    args = parser.parse_args()
    if args.repeat and not (args.measure or args.replay):
        parser.error("--repeat requires --measure or --replay")
    if args.emit:
        source = kernel(args.evidence)
        with args.emit.open("xb") as out:
            out.write(source)
        return
    if args.sanitize:
        print(json.dumps(sanitize(args.evidence), indent=2))
        return
    study = args.measure or args.replay
    roots = [study, study.with_name(study.name+"-rebuild")]
    copies = [study.with_name(study.name+suffix) for suffix in ("-repeat", "-repeat-rebuild")]
    if args.measure:
        require(not any(p.exists() for p in roots + (copies if args.repeat else [])),
                "use fresh study directories")
        with TemporaryDirectory() as scratch:
            path = Path(scratch)/"kernel.c"
            path.write_bytes(kernel(args.evidence))
            for dest in roots:
                matched.measure(dest, args.evidence/"niuepay-valid-first", BUILD, path,
                                samples=order_gate.STANDARD)
    prior = set()
    report = compare(args.evidence, study, prior_windows=prior)
    passed = consistent(report)
    if args.repeat:
        if args.measure:
            for src, dest, build in zip(roots, copies, report["builds"], strict=True):
                repeat_fresh(src, dest, build["images"])
        other = compare(args.evidence, copies[0], prior_windows=prior)
        require(report["builds"] == other["builds"] and len(prior) == 72,
                "unmatched replication")
        passed = passed and consistent(other)
        report = dict(first=report, repeat=other, consistent=passed)
    print(json.dumps(report, indent=2, allow_nan=False))
    if not passed:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
