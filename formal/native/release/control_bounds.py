"""Check execution bounds for native entries whose control flow is finite on every branch."""

import argparse
import json
import os
from collections import defaultdict, deque
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json


def successors(pc, word, imports, probes, entries, local_region):
    if word == 0xD65F03C0:
        return "return", ()
    if pc in probes:
        require(word == 0xD63F0200, "unexpected stack probe")
        return "next", (pc + 4,)
    if word & 0x7C000000 == 0x14000000:
        target = pc + 4 * signed(word % (1 << 26), 26)
        if word >> 31:
            if target in imports:
                if imports[target] in ("___stack_chk_fail", "_exit"):
                    return "stop", ()
                return "next", (pc + 4,)
            require(target in entries, "unknown internal call")
            if local_region is not None:
                return "next", (pc + 4,)
            return "call", (target, pc + 4)
        if local_region is not None and target not in local_region:
            return "return", ()
        return "next", (target,)
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 in (0x34000000, 0x36000000):
        width = 14 if word & 0x7E000000 == 0x36000000 else 19
        target = pc + 4 * signed((word >> 5) % (1 << width), width)
        return "choose", (pc + 4, target)
    return "next", (pc + 4,)


def rank_words(image, local_only):
    imports, probes = linkage(image)
    entries = set(image.starts)
    code = {}
    edges = {}
    regions = {}
    parents = defaultdict(set)
    waiting = {}
    for address in image.starts:
        body = image._function_bytes(address)
        region = range(address, address + len(body))
        for index, word in enumerate(words(body)):
            pc = address + index * 4
            code[pc] = word
            regions[pc] = address, region.stop
            kind, targets = successors(pc, word, imports, probes, entries, region if local_only else None)
            edges[pc] = kind, targets
            waiting[pc] = len(set(targets))
            for dest in targets:
                parents[dest].add(pc)
    require(set(parents) <= code.keys(), "control transfer outside the linked text")
    # Propagate finite bounds backwards. An unresolved cycle also excludes
    # every caller that can take a path to it.
    work = deque(pc for pc, remaining in waiting.items() if remaining == 0)
    bounds = {}
    while work:
        pc = work.popleft()
        kind, targets = edges[pc]
        costs = [bounds[target] for target in targets]
        bounds[pc] = 1 + (sum(costs) if kind == "call" else max(costs, default=0))
        for parent in parents[pc]:
            waiting[parent] -= 1
            if waiting[parent] == 0:
                work.append(parent)
    admitted = {pc for pc in entries if pc in bounds}
    needed = set(admitted)
    work = deque(admitted)
    while work:
        for dest in edges[work.popleft()][1]:
            if dest not in needed:
                needed.add(dest)
                work.append(dest)
    return [(pc, code[pc], bounds[pc], *regions[pc]) for pc in sorted(needed)], {p: bounds[p] for p in sorted(admitted)}


def table_source(rows):
    if not rows:
        return ".nil"
    mid = len(rows) // 2
    pc, word, budget, start, end = rows[mid]
    return (f"(.node {pc} ⟨{word:#x},{budget},{start},{end}⟩ "
            f"{table_source(rows[:mid])} {table_source(rows[mid+1:])})")


def lean_module(out, name, source):
    path = out / (name + ".lean")
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(out))
    cwd = HERE.parents[1] / "lean"
    subprocess.run(["lean", "-DwarningAsError=true", "-R", out, "-o", path.with_suffix(".olean"), path],
                   check=True, cwd=cwd, env=env)
    subprocess.run(["leanchecker", name], check=True, cwd=cwd, env=env)


def prove(image, core, out, replay=None):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    build_rules = [Path(__file__).resolve(), HERE / "ControlBounds.lean.inc", HERE.parent / "Flow.lean",
                   HERE.parent / "flow.py", HERE.parent / "macho.py", HERE.parent / "core_binding.py",
                   HERE.parent / "image/Kamotsu.toml", *(HERE.parent / "image/src").rglob("*.mkt")]
    inputs = {path.name: sha(path.read_bytes()) for path in build_rules}
    imports, probes = linkage(image)
    def array(values):
        return "#[" + ",".join(map(str, sorted(values))) + "]"

    stops = [pc for pc, name in imports.items() if name in ("_exit", "___stack_chk_fail")]
    env = "⟨" + ",".join(map(array, (image.starts, imports.keys(), stops, probes))) + "⟩"
    names = {}
    for index, (pc, _) in image.core_entries(core).items():
        name = core["fns"][index]["name"]
        names[pc] = name["module"] + "::" + name["name"]
    report = {"image_sha256": sha(image.data), "core_identity": sha(json.dumps(core, sort_keys=True).encode()),
              "verification_sources": inputs,
              "darwin_imports": sorted(imports.values()), "units": "linked instructions including RET",
              "domain": "normal ARM64 instruction execution, valid return addresses, stable Darwin ABI and returning library calls except declared termination"}
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    for label, local in (("Transitive", False), ("Local", True)):
        rows, accepted = rank_words(image, local)
        mode = str(local).lower()
        lines = ["import ControlBounds", "open Norito.Release.Bounds Norito.Native.Flow",
                 "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
                 f"def env : Env := {env}", f"def imageTable : Table := {table_source(rows)}",
                 f"theorem ranked : check env {mode} imageTable = true := by decide +kernel",
                 "def entryBounds : List (Nat × Nat) := [" + ",".join(f"({p},{n})" for p,n in accepted.items()) + "]",
                 "theorem entryCosts : entryBounds.all (fun (pc, n) => 0 < n && creditAt imageTable pc == n) = true := by decide +kernel",
                 "theorem entryFinishes (pc n : Nat) (entry : (pc,n) ∈ entryBounds) (choices : Nat → Nat → Bool) :",
                 f"    runs (program env {mode} imageTable) choices n [pc] = true := by",
                 "  have h := (List.all_eq_true.mp entryCosts) (pc,n) entry",
                 "  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h",
                 f"  apply finishes env {mode} imageTable ranked",
                 "  · simpa [valid, h.2] using h.1", "  · simp [weight, h.2]"]
        pc, _, bound, lo, hi = rows[0]
        # A B to its own PC has no strictly descending successor.
        lines += [f"example : ((decode env {mode} {lo} {hi} {pc} 0x14000000).map "
                  f"(fits (creditAt imageTable) {bound})).getD false = false := by decide +kernel"]
        lean_module(out, label, "\n".join(lines) + "\n")
        report[label.lower()] = {
            "instructions_in_proof": len(rows),
            "entry_bounds": {names.get(pc, image.function(pc)[0]): n for pc,n in accepted.items()},
            "core_entries": len(accepted.keys() & names.keys()),
            "source_sha256": sha((out / (label + ".lean")).read_bytes()),
        }
    if replay:
        require(json.loads(replay.read_bytes()) == report, "replayed execution bounds differ")
    require(inputs == {p.name: sha(p.read_bytes()) for p in build_rules}, "proof inputs changed")
    write_json(out / "bounds.json", report)
    return report


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        args.add_argument("--" + key, type=Path, required=True)
    args.add_argument("--replay", type=Path)
    opts = args.parse_args()
    result = prove(Image(opts.image), json.loads(opts.core.read_bytes()), opts.out, opts.replay)
    for label in ("transitive", "local"):
        print(label, result[label]["core_entries"], "Core entries")
