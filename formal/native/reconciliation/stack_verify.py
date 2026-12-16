#!/usr/bin/env python3
"""Build the physical stack and caller from the measured deferred release.

Use --archive with the earlier 7f2d9dfc-delta-caller directory. Build
all imported modules afresh, without loading objects from the archive.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import caller_verify as caller
else:
    import caller_verify as caller

HERE = Path(__file__).resolve().parent
arm, verify, expect, require = caller.arm, caller.verify, caller.expect, caller.require
NS = "A64.Deferred.Spill"
PHYSICAL = "A64.Deferred.Physical."
PRINTS = {
    "SpillMemory": (NS, "scalarWord Outside.view location checked stored"),
    "SpillStep": (NS, "sites instruction"),
    "SpillInstruction": (NS, "capturedEq updateEq"),
    "SpillHead": (NS, "atCut"),
    "SpillSuffix": (NS + ".Suffix", "start next below endSync"),
    "SpillRun": (NS, "savedLayout segment"),
    "SpillBatch": (NS, "paths batch"),
    "SpillAdapter": (NS, "restore returned"),
}


def run_source():
    # Use exactly the same branch dispatch and simulation cases as the
    # record-only audit, generalized from a final outcome to any cut.
    source = "DeferredStoreRun.lean"
    dispatch = caller.part(source, "private def condition ", "/-- Replay the same segment")
    branch = caller.part(source, "private theorem picked ", "private theorem dispatchEq ")
    require(branch.count("Related x mem out") == 9, "changed replay relation")
    return caller.project((HERE / "SpillRun.lean.in").read_text(), {
        "DISPATCH": dispatch.rstrip(),
        "BRANCH": branch.replace("Related x mem out", "Related e n mem out").rstrip(),
    })


def compile_graph(modules, out, lean_bin, jobs, *, extra_prints=None):
    """Start a dependent only after both tools accepted all its imports."""
    import os
    import re
    import subprocess
    from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

    require(1 <= jobs <= 16, "choose between one and sixteen proof workers")
    env = dict(os.environ, LEAN_PATH=str(out.resolve()),
               PATH=str(lean_bin.resolve()) + os.pathsep + os.environ["PATH"])
    lean = lean_bin.resolve() / "lean"
    checker = lean_bin.resolve() / "leanchecker"
    prints = {**arm.PRINTS, **caller.PRINTS, **PRINTS}
    if extra_prints is not None:
        require(prints.keys().isdisjoint(extra_prints), "extension shadows a qualified proof module")
        prints.update(extra_prints)
    pending = {}
    for name, source in modules.items():
        (out / (name + ".lean")).write_bytes(source)
        pending[name] = set(re.findall(r"^import (\w+)", source.decode(), re.MULTILINE)) & modules.keys()

    def check(name):
        print("Checking", name, flush=True)
        flags = [] if name in arm.PRINTS else ["-DautoImplicit=false", "-DwarningAsError=true"]
        with (out / (name + ".log")).open("wb") as log:
            for command in ([lean, "-j1", "-s65536", *flags, "-o", name + ".olean", name + ".lean"],
                            [checker, name]):
                subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        caller.base.count_verify.checked(name, out, prints=prints)
        print("Passed", name, flush=True)

    active, done = {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        while pending or active:
            for name in list(pending):
                if len(active) < jobs and pending[name] <= done:
                    active[executor.submit(check, name)] = name
                    del pending[name]
            require(active, "cyclic proof dependencies")
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in completed:
                task.result()
                done.add(active.pop(task))

LIFT = ("Send", "Sequence", "Verdict", "Trace", "Failure")
PRINTS["SpillHandoff"] = (PHYSICAL + "Handoff", "liveBank bank one")
PRINTS["SpillLive"] = (PHYSICAL + "Live", "passed restored counterEq")
for suffix in LIFT:
    PRINTS["Spill" + suffix] = (PHYSICAL + suffix, caller.PRINTS["Deferred" + suffix][1])
PRINTS["SpillImage"] = (PHYSICAL + "Image", "bound counters outcome iffValid firstInvalid")
PRINTS["SpillControls"] = (NS + ".Controls", "changed single pair edits")


def live_send(raw):
    """Thread x21 through x28 into the adapter and check them after the BL."""
    changes = (
        ("import SpillHandoff", "import SpillLive", 1),
        ("open Path (args link lengths)", "open Path (link lengths)", 1),
        ("args s c ", "Live.args x s c ", 4),
        ("Path.counterEq (s := s)", "Live.counterEq (x := x) (s := s)", 1),
        ("r.fp = s.fp ∧", "r.fp = s.fp ∧ Live.retained y z = true ∧", 1),
        ("y 29 = s.fp ∧", "y 29 = s.fp ∧ Live.retained y z = true ∧", 2),
        ("⟨rfl, rfl, rfl, rfl, rfl, rfl⟩", "⟨rfl, rfl, rfl, rfl, Live.restored y slide out, rfl, rfl⟩", 1),
    )
    for before, after, count in changes:
        require(raw.count(before) == count, "changed caller projection " + before)
        raw = raw.replace(before, after)
    return raw


def lift(suffix):
    """Reuse the caller theorem statements and proofs with the byte-backed handoff."""
    name = "Deferred" + suffix
    raw = (HERE / (name + ".lean")).read_text()
    scope = "NiuePay.A64.Deferred." + suffix
    require(raw.count(scope) == 2, "ambiguous caller module " + name)
    raw = raw.replace(scope, "NiuePay." + PHYSICAL + suffix)
    for dep in ("Handoff", *LIFT):
        raw = raw.replace("import Deferred" + dep + "\n", "import Spill" + dep + "\n")
    return (live_send(raw) if suffix == "Send" else raw).encode()


def sources():
    generated = {"Spill" + suffix: lift(suffix) for suffix in LIFT}
    generated["SpillRun"] = run_source()
    return caller.sources(PRINTS, generated)


def stack_operand(w):
    """Independent bit fields for the SP forms in this fragment."""
    if w & 0xffc003ff in (0xd10003ff, 0x910003ff):
        name = "sub" if w & 0x40000000 else "add"
        return f".{name}Sp {w >> 10 & 4095}"
    base = w & 0xffc003e0
    if base in (0xa90003e0, 0xa94003e0):
        name = "ldp" if w & 0x400000 else "stp"
        imm = w >> 15 & 127
        distance = (imm - 128 if imm >= 64 else imm) * 8
        return f".{name} {w & 31} {w >> 10 & 31} 31 {distance}"
    if base in (0xf90003e0, 0xf94003e0):
        name = "ldr" if w & 0x400000 else "str"
        return f".{name} {w & 31} 31 {(w >> 10 & 4095) * 8}"
    return None


def inventory(raw, ops):
    """Check SP fields at every PC against the independently parsed LLVM listing."""
    from collections import Counter
    import struct

    expect("ARM64 extent", [len(raw), len(ops)], [1416, 354])
    sites, counts = [], Counter()
    for pc, (w, op) in enumerate(zip(struct.unpack("<354I", raw), ops, strict=True)):
        fields = op.split()
        name = fields[0]
        stack = name in (".subSp", ".addSp") or (
            name in (".stp", ".ldp", ".str", ".ldr", ".indexed") and fields[-2] == "31")
        expect("SP operands at " + str(pc), stack_operand(w), op if stack else None)
        if not stack:
            continue
        counts[name] += 1
        sites.append({"pc": pc, "word": hex(w), "operands": op})
        for bit in range(32):
            require(stack_operand(w ^ (1 << bit)) != op, "undetected SP operand edit")
    expect("stack forms", dict(counts), {".addSp": 1, ".subSp": 1, ".stp": 10, ".ldp": 6, ".ldr": 17})
    return {"sites": sites, "counts": dict(counts), "changed_bits": 32 * len(sites)}


def inspect(root, out):
    from tempfile import TemporaryDirectory
    image = root / "arm/validation/delta-run/measure"
    with TemporaryDirectory(prefix="deferred-sp-") as folder:
        raw, ops = arm.deferred_code.listing(image, Path(folder), saved=out / "deferred-llvm.txt")
    return inventory(raw, ops)


def report(root, out, modules):
    for path, digest in verify.inventory(root / "proof").items():
        require(caller.base.mixes.digest(out / path) == digest, "changed caller proof " + path)
    checked = {}
    for name, source in modules.items():
        require((out / (name + ".lean")).read_bytes() == source, "changed stack source " + name)
        checked[name] = {
            "sha256": {ext: caller.base.mixes.digest(out / (name + "." + ext))
                       for ext in ("lean", "olean", "log")},
            "theorems": caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"caller_sha256": caller.base.mixes.digest(out / "caller-report.json"),
            "body_sha256": arm.deferred_code.BODY, "stack": inspect(root, out), "modules": checked}


def build(root, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "use a fresh output directory")
    previous = root / "arm"
    typed = caller.base.build(previous / "validation", out, lean_bin)
    batch, machine, listing = arm.generate(previous / "validation", objdump)
    (out / "deferred-llvm.txt").write_bytes(listing)
    wrapper, meta = caller.generate(previous)
    modules = sources()
    graph = {**batch, **wrapper, **modules}
    require(len(graph) == len(batch) + len(wrapper) + len(modules), "overlapping module names")
    compile_graph(graph, out, lean_bin, jobs)
    linked = arm.report(out, batch, machine, typed)
    (out / "deferred-report.json").write_bytes(arm.encoded(linked))
    call = caller.report(out, wrapper, meta, linked)
    (out / "caller-report.json").write_bytes(arm.encoded(call))
    result = report(root, out, modules)
    (out / "stack-report.json").write_bytes(arm.encoded(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    parser.add_argument("--objdump", type=Path, help="path to a trusted llvm-objdump")
    args = parser.parse_args()
    record = build(args.archive, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(record["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in record["modules"].values()))
