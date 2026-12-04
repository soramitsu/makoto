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
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from call_graph_branches import check as compare_branches
from call_graph_mutations import check as reject_bad_words


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    saniwa = ROOT / "formal/saniwa"
    paths = {
        *HERE.glob("call_graph*.py"), HERE / "call_graph.lean.inc",
        *(HERE.parent / name for name in ("Flow.lean", "flow.py", "macho.py")),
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
        report["unconditional_branches"] = compare_branches(candidate)
        report["rejected_word_mutations"] = reject_bad_words(candidate)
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
                "branches": ["python3", str(HERE / "call_graph_branches.py"), str(image)],
                "mutations": ["python3", str(HERE / "call_graph_mutations.py"), str(image)],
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
    parser.add_argument("out", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect-sources")
    args = parser.parse_args()
    report = check(args.image, args.out, args.replay, args.expect_sources)
    print(json.dumps({k: v for k, v in report.items() if k not in ("reproduce", "verification_sources")}, sort_keys=True))
