"""Produce, replay and audit Saniwa evidence for one linked AArch64 call graph.

From the Makoto root, produce with
    python3 formal/native/release/call_graph.py IMAGE OUT
and independently replay with
    python3 formal/native/release/call_graph.py IMAGE REPLAY_OUT --replay OUT/call-graph.a2.json
Both commands also run the branch correspondence and mutation controls.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from flow import annotate, bound_pointer, linkage, words
from macho import Image, require


def observe(image, mode):
    """Bind contiguous text, validated Darwin slots and independent Flow depths."""
    imports, probes = linkage(image)
    starts = set(image.starts)
    text = image.text
    functions, links, depths = [], [], []
    for pc in image.starts:
        code = image._function_bytes(pc)
        require(image._ranges[pc][0] == text.offset + pc - text.addr,
                "call-graph function outside mapped text")
        functions.append([pc, len(code)])
        if mode == "branches":
            insns = words(code)
            stack, _ = annotate(pc, insns, starts, imports, probes)
            for i, word in enumerate(insns):
                if word >> 26 == 5:
                    require(stack[i] is not None, "unreachable unconditional branch")
                    depths.append([pc + 4 * i, stack[i]])
    for pc in [*imports, *(p - 8 for p in sorted(probes))]:
        adrp, ldr, transfer = words(image.read(pc, 12))
        slot = bound_pointer(pc, adrp, ldr)
        symbol = imports.get(pc, "___chkstk_darwin")
        require(image.bind_names.get(slot) == (symbol, 1, 0), "incorrect Darwin binding")
        kind = 0 if pc not in imports else 2 if symbol in ("_exit", "___stack_chk_fail") else 1
        links.append([pc, kind, adrp, ldr, transfer, slot])
    return encoded(dict(base=text.addr, stop=text.addr + text.size, file=text.offset,
                        functions=functions, imports=sorted(imports.values()), links=links, depths=depths))


def generate(path, mode):
    image = Image(path)
    data = [image.data, observe(image, mode), (HERE / "call_graph.lean.inc").read_bytes().strip(),
            (HERE / "call_graph_branches.lean.inc").read_bytes().strip()]
    return json.loads(run_checker("release/call_rank", [mode], data))


def control(path, mode):
    record = generate(path, mode)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(folder))
        name = "Branches" if mode == "branches" else "CallGraphMutations"
        source = folder / (name + ".lean")
        source.write_text(record["source"])
        modules = [(source, folder)]
        if mode == "branches":
            modules.insert(0, (HERE.parent / "Flow.lean", HERE.parent))
        for file, root in modules:
            subprocess.run(["lean", "-DwarningAsError=true", "-R", root, "-o",
                            folder / (file.stem + ".olean"), file],
                           env=env, cwd=HERE.parents[1] / "lean", check=True)
        subprocess.run(["leanchecker", name], env=env, cwd=HERE.parents[1] / "lean", check=True)
    return record["result"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    saniwa = ROOT / "formal/saniwa"
    paths = {
        *HERE.glob("call_graph*.py"), *HERE.glob("call_graph*.lean.inc"),
        HERE / "call_rank/Kamotsu.toml", *(HERE / "call_rank/src").rglob("*.mkt"),
        *(HERE.parent / name for name in ("Flow.lean", "flow.py", "macho.py", "core_binding.py")),
        HERE.parent / "image/Kamotsu.toml", *(HERE.parent / "image/src").rglob("*.mkt"),
        ROOT / "crates/saniwa/examples/norito_call_graph.rs", ROOT / "Cargo.lock",
        ROOT / "crates/saniwa/Cargo.toml", *(ROOT / "crates/saniwa/src").rglob("*.rs"),
        *saniwa.glob("*.lean"), *(saniwa / "Saniwa").rglob("*.lean"),
        *(saniwa / name for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")),
    }
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(paths)}


def check(image, out, previous=None, expected_sources=None):
    image, out = image.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bundle = out / "call-graph.a2.json"
    before = sources()
    source_hash = digest(json.dumps(before, sort_keys=True, separators=(",", ":")).encode())
    if expected_sources is not None and source_hash != expected_sources:
        raise ValueError("call-graph verification sources differ from the requested digest")

    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        candidate = work / "candidate.dylib"
        candidate.write_bytes(image.read_bytes())
        evidence = work / "evidence.json"
        if previous is not None:
            shutil.copyfile(previous, evidence)
        mode = "replay" if previous is not None else "produce"
        args = ["cargo", "run", "--locked", "--release", "-q", "-p", "saniwa", "--example",
                "norito_call_graph", "--", mode, candidate, work, evidence]
        log = work / "call-graph.log"
        with log.open("w") as output:
            result = subprocess.run(args, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT)
        if result.returncode:
            raise ValueError(log.read_text(errors="replace")[-3500:])
        report = json.loads(log.read_text().splitlines()[-1])
        if report["image_sha256"] != digest(candidate.read_bytes()) or image.read_bytes() != candidate.read_bytes():
            raise ValueError("call-graph certificate has the wrong image identity")
        report["unconditional_branches"] = control(candidate, "branches")
        report["rejected_word_mutations"] = control(candidate, "mutations")
        if sources() != before:
            raise ValueError("call-graph verification sources changed during the check")

        raw = evidence.read_bytes()
        bases = {json.loads(obj)["base"] for obj in json.loads(raw)["objects"]}
        if len(bases) != 1:
            raise ValueError("A2 objects use different verifier bases")
        report.update(
            bundle_sha256=digest(raw), base=bases.pop(), mode=mode,
            verification_sources=before, verification_sources_sha256=source_hash,
            reproduce={
                "cwd": str(ROOT),
                "produce": ["python3", str(HERE / "call_graph.py"), str(image), str(out)],
                "replay": ["python3", str(HERE / "call_graph.py"), str(image), str(out / "replay"),
                           "--replay", str(bundle), "--expect-sources", source_hash],
                "branches": ["python3", str(HERE / "call_graph.py"), "--branches", str(image)],
                "mutations": ["python3", str(HERE / "call_graph.py"), "--mutations", str(image)],
            },
        )
        receipt = work / "report.json"
        receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        evidence.replace(bundle)
        log.replace(out / "call-graph.log")
        receipt.replace(out / "report.json")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("out", nargs="?", type=Path)
    options = parser.add_mutually_exclusive_group()
    for action in ("emit", "branches", "mutations"):
        options.add_argument("--" + action, dest="action", action="store_const", const=action)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect-sources")
    args = parser.parse_args()
    if args.action:
        if args.out or args.replay or args.expect_sources:
            parser.error("standalone checks require only the linked image")
        if args.action == "emit":
            print(json.dumps(generate(args.image, "emit")))
        elif args.action == "branches":
            print(json.dumps(control(args.image, args.action), sort_keys=True))
        else:
            print("Rejected " + ", ".join(control(args.image, args.action)))
        sys.exit(0)
    if args.out is None:
        parser.error("produce and replay require an output directory")
    report = check(args.image, args.out, args.replay, args.expect_sources)
    print(json.dumps({k: v for k, v in report.items() if k not in ("reproduce", "verification_sources")}, sort_keys=True))
