"""Certify ARM64 normal control-flow edges and stack balance of a linked Norito library."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image, require

HERE = Path(__file__).resolve().parent
PIN = HERE.parent / "lean"


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def words(data):
    return [w for (w,) in struct.iter_unpack("<I", data)]


def bound_pointer(pc, adrp, ldr):
    require(
        adrp & 0x9F00001F == 0x90000010 and ldr & 0xFFC003FF == 0xF9400210,
        "expected ADRP x16; LDR x16,[x16,#offset]",
    )
    imm = (adrp >> 5 & 0x7FFFF) << 2 | adrp >> 29 & 3
    return (pc & ~4095) + 4096 * signed(imm, 21) + 8 * (ldr >> 10 & 4095)


def linkage(img):
    stubs = img._section("__TEXT", "__stubs")
    imports = {}
    allowed = {"_exit", "___stack_chk_fail", "_memcpy", "_memmove", "_bzero", "_fwrite"}
    require(stubs.size % 12 == 0, "unexpected stub width")
    for pc in range(stubs.addr, stubs.addr + stubs.size, 12):
        adrp, ldr, br = words(img.read(pc, 12))
        require(br == 0xD61F0200, "unsupported import stub")
        sym, ordinal, addend = img.bind_names[bound_pointer(pc, adrp, ldr)]
        require(ordinal == 1 and addend == 0 and sym in allowed, "unsupported import")
        imports[pc] = sym
    probes = set()
    for start in img.starts:
        data = words(img._function_bytes(start))
        for n, w in enumerate(data):
            if w == 0xD63F0200:
                pc = start + 4 * n
                require(n >= 2, "truncated indirect call sequence")
                ptr = bound_pointer(pc - 8, data[n - 2], data[n - 1])
                require(
                    img.bind_names.get(ptr) == ("___chkstk_darwin", 1, 0),
                    "indirect call does not resolve to the stack probe",
                )
                probes.add(pc)
    require(img.dylibs == ["/usr/lib/libSystem.B.dylib"], "unexpected library dependency")
    return imports, probes


def stack_delta(w):
    group, rn, rd = w >> 25 & 15, w >> 5 & 31, w & 31
    if group in (7, 15):
        return 0
    if group in (5, 13):
        require(
            not (w & 0x1FE00000 == 0x0B200000 and rd == 31 and not w >> 29 & 1),
            "unsupported extended register SP update",
        )
        return 0
    if group in (8, 9):
        op = w & 0x1F800000
        if op == 0x11000000:
            if rd != 31 or w >> 29 & 1:
                return 0
            require(rn == 31, "non-relative stack update")
            k = (w >> 10 & 4095) << (12 if w >> 22 & 1 else 0)
            return k if w >> 30 & 1 else -k
        if op == 0x12000000:
            require(rd != 31 or w >> 29 & 3 == 3, "logical write to SP")
            return 0
        if w & 0x1F000000 == 0x10000000 or op in (0x12800000, 0x13000000, 0x13800000):
            return 0
    if group in (4, 6, 12, 14):
        if rn != 31:
            return 0
        if w & 0x3A000000 == 0x28000000:
            mode = w >> 23 & 3
            scale = 2 + ((w >> 30 & 3) if w >> 26 & 1 else w >> 31 & 1)
            return -(signed(w >> 15 & 127, 7) << scale) if mode in (1, 3) else 0
        op = w & 0x3B000000
        if op in (0x39000000, 0x18000000):
            return 0
        if op == 0x38000000:
            mode = w >> 10 & 3
            if w >> 21 & 1:
                require(mode == 2, "unsupported SP load/store")
                return 0
            return -signed(w >> 12 & 511, 9) if mode in (1, 3) else 0
    raise ValueError(f"unrecognized instruction {w:08x}")


def annotate(start, insns, entries, imports, probes):
    """Untrusted dataflow producer. Flow.lean checks the annotations against every word."""
    depths = [None] * len(insns)
    todo = [(start, 0)]
    counts = Counter()
    end = start + 4 * len(insns)

    def branch(pc):
        require(pc not in probes and pc + 4 not in probes, "jump into stack probe sequence")
        return pc

    while todo:
        pc, d = todo.pop()
        require(start <= pc < end and (pc - start) % 4 == 0, "cross-function fallthrough or branch")
        n = (pc - start) // 4
        if depths[n] is not None:
            require(depths[n] == d, f"inconsistent stack depth at {pc:#x}")
            continue
        require(d >= 0 and d % 16 == 0, f"invalid stack depth {d} at {pc:#x}")
        depths[n] = d
        w = insns[n]
        if w == 0xD65F03C0:
            require(d == 0, f"RET with live stack at {pc:#x}")
            counts["returns"] += 1
            continue
        if w == 0xD63F0200:
            require(pc in probes, "unbound indirect call")
            counts["stack_probe_calls"] += 1
        elif w & 0x7C000000 == 0x14000000:
            dst = branch(pc + 4 * signed(w & 0x3FFFFFF, 26))
            if w >> 31:
                require(dst in entries or dst in imports, "unknown call destination")
                counts["direct_calls"] += 1
                if imports.get(dst) in ("_exit", "___stack_chk_fail"):
                    continue
            elif start <= dst < end:
                todo.append((dst, d))
                continue
            else:
                require(d == 0 and dst in entries, "invalid tail call")
                counts["tail_calls"] += 1
                continue
        elif w & 0xFF000010 == 0x54000000 or w & 0x7E000000 in (0x34000000, 0x36000000):
            width = 14 if w & 0x7E000000 == 0x36000000 else 19
            todo.append((branch(pc + 4 * signed(w >> 5 & ((1 << width) - 1), width)), d))
            counts["conditional_branches"] += 1
        else:
            d += stack_delta(w)
        todo.append((pc + 4, d))
    return depths, counts


def literal(items, convert=str):
    return "#[" + ",".join(convert(x) for x in items) + "]"


def lean_lookup(rows):
    """Emit a balanced constant table over the sorted instruction addresses."""
    if len(rows) == 1:
        return str(rows[0][1])
    mid = len(rows) // 2
    return f"(if p < {rows[mid][0]} then {lean_lookup(rows[:mid])} else {lean_lookup(rows[mid:])})"


def stack_budgets(img, entries, imports, probes):
    annotations = {}
    outgoing = {}
    for start in img.starts:
        code = words(img._function_bytes(start))
        depths, counts = annotate(start, code, entries, imports, probes)
        require(None not in depths, "unreachable words require a different annotation")
        annotations[start] = depths, counts
        calls = {}
        for index, (word, depth) in enumerate(zip(code, depths, strict=True)):
            if word & 0x7C000000 != 0x14000000:
                continue
            dest = start + 4 * (index + signed(word & 0x3FFFFFF, 26))
            if dest in entries and (word >> 31 or not start <= dest < start + 4 * len(code)):
                calls[dest] = max(calls.get(dest, 0), depth)
        outgoing[start] = calls
    budgets, ranks = {}, {}
    for start in TopologicalSorter(outgoing).static_order():
        calls = outgoing[start]
        budgets[start] = max(
            [max(annotations[start][0])] + [d + budgets[callee] for callee, d in calls.items()]
        )
        ranks[start] = max([0] + [1 + ranks[callee] for callee in calls])
    return annotations, budgets, ranks


def run(image, build):
    img = Image(image)
    imports, probes = linkage(img)
    entries = set(img.starts)
    require(all(s not in probes and s + 4 not in probes for s in entries), "entry inside stack probe")
    nr = sorted(p for p, s in imports.items() if s in ("_exit", "___stack_chk_fail"))
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(build))

    def lean(*args):
        subprocess.run(args, cwd=PIN, env=env, check=True)

    lean(
        "lean",
        "-DwarningAsError=true",
        "-R",
        str(HERE),
        "-o",
        str(build / "Flow.olean"),
        str(HERE / "Flow.lean"),
    )
    annotations, budgets, ranks = stack_budgets(img, entries, imports, probes)
    header = [
        "import Flow",
        "open Norito.Native.Flow",
        "set_option maxRecDepth 1048576",
        "set_option maxHeartbeats 0",
        "namespace Candidate",
        "def budget (p : Nat) : Nat := " + lean_lookup(sorted(budgets.items())),
        "def rank (p : Nat) : Nat := " + lean_lookup(sorted(ranks.items())),
        f"def env : Env := ⟨{literal(sorted(entries))},{literal(sorted(imports))},"
        f"{literal(nr)},{literal(sorted(probes))}⟩",
    ]
    totals = Counter()
    routines = []
    declarations = []
    batch_words = 0
    batch = 0

    batches = []

    def finish_batch():
        nonlocal batch, batch_words
        if declarations:
            name = f"FlowCandidate{batch}"
            (build / (name + ".lean")).write_text("\n".join(header + declarations + ["end Candidate"]) + "\n")
            batches.append((name, batch_words))
            declarations.clear()
            batch_words = 0
            batch += 1

    def check_batch(item):
        name, count = item
        lean(
            "lean",
            "-j1",
            "-M4096",
            "-DwarningAsError=true",
            "-R",
            str(build),
            "-o",
            str(build / (name + ".olean")),
            str(build / (name + ".lean")),
        )
        lean("leanchecker", name)
        print(f"Replayed {count} linked instructions in {name}", flush=True)

    for ix, start in enumerate(img.starts):
        data = img._function_bytes(start)
        insns = words(data)
        depths, cnts = annotations[start]
        totals.update(cnts)
        reached = [d for d in depths if d is not None]
        routines.append(
            {
                "address": start,
                "sha256": hashlib.sha256(data).hexdigest(),
                "instructions": len(insns),
                "reachable": len(reached),
                "max_stack_bytes": max(reached),
                "max_internal_stack_bytes": budgets[start],
                "max_nested_internal_calls": ranks[start],
            }
        )
        require(None not in depths, "unreachable words require a different annotation")
        if batch_words and batch_words + len(insns) > 450:
            finish_batch()
        batch_words += len(insns)
        runs = [(start + 4 * n, d) for n, d in enumerate(depths) if n == 0 or d != depths[n - 1]]

        rows = ",".join(f"({start + 4 * j},{w:#x})" for j, w in enumerate(insns))
        arg = "p" if len(runs) > 1 else "_"
        declarations.extend(
            [
                f"def f{ix} : Routine := ⟨{start},{start + len(data)},[{rows}],"
                f"fun {arg} => {lean_lookup(runs)}⟩",
                f"theorem invariant{ix} : check env f{ix} = true := by decide +kernel",
                f"theorem bounded{ix} : f{ix}.code.all (boundedWord env budget rank f{ix}) = true := by decide +kernel",
            ]
        )
    finish_batch()
    # The modules share an immutable image and have no cross-batch imports.
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        list(pool.map(check_batch, batches))
    return {
        "image_sha256": hashlib.sha256(img.data).hexdigest(),
        "routines": routines,
        "counts": dict(totals),
        "imports": imports,
        "stack_probe_sites": sorted(probes),
        "replay": "lean +kernel and leanchecker",
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--image", required=True, type=Path)
    cli.add_argument("--output", required=True, type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="norito-flow-") as tmp:
        report = run(args.image, Path(tmp).resolve())
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"{len(report['routines'])} routines checked, "
        f"{sum(r['reachable'] for r in report['routines'])} reachable instructions"
    )
