#!/usr/bin/env python3
"""Replay the 839-goal carry variant against the original NiuePay benchmark."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import source, timing, verify
else:
    import source
    import timing
    import verify

# verify adds the local reconciliation benchmark directory to the module path.
import carry

CORE = "sha256:53d645955744ecac975d7ab0641cce9f2a4411fb7b6cfd6ee1923a685984f688"
TREE = "sha256:a2e4c535b78291e3aaf95ffcd387be9f1f52626a1a6fa75e85dbeff34f84aac6"
BUILD = "sha256:7f2d9dfcac9bb5dd8e75f2a4e1e129a19a0c62d6056d9d947ac3ebba24417d4a"
BASE = "0f04084d4511a3f8b3e2a174f913d31bfe2f5ba7ecafb735d7304d7ac31accbf"
RECEIPT = "d132b9c0c4df439ee90d5fc3a844b6164685f82442970a5c0fd4a8002ccfae51"
TOTAL = 839
GOALS = {"add_wide": 14, "record_one": 279, "record_batch": 276}
expect = source.expect
require = verify.require


def compare_goals(before, after):
    """Witness bytes are tied to a release. Compare the statements by ID."""
    def index(receipt):
        return {p["id"]: [p["class"], p["goal"], p["depends_on"]] for p in receipt["obligations"]}

    old, new = index(before), index(after)
    shared = old.keys() & new.keys()
    changed = old.keys() ^ new.keys()
    require(all(k.startswith("reconciliation::add_wide#") for k in changed),
            "changed obligation outside add_wide")
    for key in shared:
        expect(key, new[key], old[key])
    outside = sum(not k.startswith("reconciliation::add_wide#") for k in shared)
    expect("shared obligations", [outside, len(shared)], [825, 826])
    # Include the retired and added statements and the order and evidence
    # of all goals, which the shared-ID comparison alone cannot establish.
    expect("baseline receipt", verify.digest(source.canonical(before)), BASE)
    expect("carry receipt", verify.digest(source.canonical(after)), RECEIPT)
    return {"unchanged_outside_helper": outside, "unchanged": len(shared),
            "removed": sorted(old.keys() - shared), "added": sorted(new.keys() - shared)}


def check_source(package, base, expected):
    return project(package, base, expected, carry.prepare, "carry", CORE, TREE, TOTAL,
                   GOALS, compare_goals)


def project(package, base, expected, prepare, label, core, tree, total, goals, compare):
    # Reproduce the complete variant, including contracts, from pinned inputs.
    prepare(base, expected)
    files = []
    for name, role in source.SOURCES.items():
        data = (package / name).read_bytes()
        require(data == (expected / name).read_bytes(), f"changed {label} source " + name)
        files.append({"path": name, "role": role, "digest": source.digest("source", data)})
    expect("source tree", source.digest("source-tree", source.canonical(files)), tree)
    relative = Path("target/release") / source.PACKAGE
    release = package / relative
    raw = release.read_bytes()
    receipt = release.with_suffix(".ofuda").read_bytes()
    ofuda = json.loads(receipt)
    require(source.canonical(ofuda) == receipt, f"noncanonical {label} Ofuda")
    expect("source inventory", ofuda["sources"], {"files": files, "tree": tree})
    expect("artifact", ofuda["artifact"],
           {"name": source.PACKAGE, "size": len(raw), "digest": source.digest("artifact", raw)})
    expect("Core", [source.digest("core", raw), ofuda["core"]], [core, core])
    expect("release", [ofuda["stage"], ofuda["package"], ofuda["toolchain"]["saniwa_profile"],
                       ofuda["toolchain"]["build"]],
           ["S0", {"kind": "lib", "name": source.PACKAGE, "version": "0.1.0"}, "makoto-linear/4", BUILD])
    expect("assumptions", [ofuda["assumptions"], ofuda["partial"], ofuda["intrinsics"]], [[], [], []])
    expect("proof summary", ofuda["summary"], {"assumed": 0, "open": 0, "proved": total, "total": total})
    proofs = ofuda["obligations"]
    expect("unique goals", [len(proofs), len({p["id"] for p in proofs})], [total, total])
    for proof in proofs:
        expect(proof["id"], [proof["status"], proof["axioms"]], ["proved", []])
    require({p["evidence"] for p in proofs} ==
            {"sha256:" + p.name for p in release.with_suffix(".evidence").iterdir()},
            f"{label} evidence inventory mismatch")
    counts = Counter(p["id"].split("#")[0] for p in proofs)
    expect("function goals", {key: counts["reconciliation::" + key] for key in goals}, goals)
    before = json.loads((base / "package" / relative.with_suffix(".ofuda")).read_bytes())
    return {"source_tree": tree, "core": core, "artifact": ofuda["artifact"]["digest"],
            "ofuda_sha256": verify.digest(receipt), "proved": total, "function_obligations": goals,
            "summary": ofuda["summary"], "comparison": compare(before, ofuda)}


def check(root: Path, base: Path, tools: Path, work: Path, *,
          expected_obligations=TOTAL, project_source=check_source):
    """Use a fresh work directory and one local tool pair for the entire replay."""
    work = work.absolute()
    work.mkdir(exist_ok=True)
    require(not any(work.iterdir()), "replay needs an empty work directory")
    frozen = work / "tools"
    frozen.mkdir()
    for name in ("kamotsu", "makotoc"):
        shutil.copy2(tools / name, frozen / name)
    root = shutil.copytree(root, work / "archive", symlinks=True)
    base = shutil.copytree(base, work / "base", symlinks=True)
    verify.inputs(base, frozen)
    info = verify.inputs(root, frozen, expected_obligations=expected_obligations)
    projection = project_source(root / "package", base, work / "expected")
    report = {"manifest_sha256": verify.digest((root / "manifest.json").read_bytes()),
              "baseline_manifest_sha256": verify.digest((base / "manifest.json").read_bytes()),
              "timing": timing.check(root, info),
              "source": verify.replay(root, frozen, work, projection),
              "rebuild": verify.rebuild(root, info, work)}
    require(verify.inputs(root, frozen, expected_obligations=expected_obligations) == info,
            "archived inputs changed during replay")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="archived 839-goal run")
    parser.add_argument("--base", type=Path, required=True, help="original 844-goal run")
    parser.add_argument("--tools", type=Path, required=True, help="trusted kamotsu and makotoc directory")
    parser.add_argument("--output", type=Path, help="new JSON report file")
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error("--output must be a new file")
    with tempfile.TemporaryDirectory(prefix="carry-replay-") as tmp:
        report = check(args.archive, args.base, args.tools, Path(tmp))
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            f.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
