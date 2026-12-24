"""Reproduce the configuration proof study without changing a library checkout."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES))
import checkout

if __package__:
    from . import controls
else:
    import controls

ROOT = "iroha_config_base"


def export(destination):
    """Apply study patches only in the disposable source closure."""
    pins = checkout.load_export_sources(LIBRARIES)
    patches = checkout.release_patches(LIBRARIES, pins, services=True)
    revisions = json.loads((HERE / "revisions.json").read_bytes())
    for name, row in revisions.items():
        if pins[name] != {key: row[key] for key in ("url", "revision", "sha256")}:
            raise ValueError(f"Changed upstream pin for {name}")
        if name in patches:
            patch = patches[name]
            if (hashlib.sha256(patch["bytes"]).hexdigest() != row["patch_sha256"]
                    or patch["sha256"] != row["after"]):
                raise ValueError(f"Changed study input for {name}")
        elif "after" in row:
            raise ValueError(f"Missing patch for {name}")
    names = checkout.export_release(
        LIBRARIES, pins, patches, ROOT, destination, services=True
    )
    if names != sorted(revisions):
        raise ValueError(f"Dependency closure changed to {names}")


def summary(report):
    if (report["package"] != ROOT or report["profile"] != "makoto-linear/4"
            or report["definition_admission_error"] or report["unadmitted_definitions"]):
        raise ValueError("Unexpected package, profile or definition admission result")
    rows = report["obligations"]
    if any(type(report[key]) is not int for key in ("total", "open", "replayed")):
        raise ValueError("Invalid replay counts")
    if not rows or len({r["id"] for r in rows}) != len(rows) or len(rows) != report["total"]:
        raise ValueError("Duplicate or missing obligation")
    if any(type(r["replayed"]) is not bool or r["replayed"] != (r["open_reason"] is None)
           for r in rows):
        raise ValueError("Missing or inconsistent replay outcome")
    remaining = [r["id"] for r in rows if not r["replayed"]]
    if len(remaining) != report["open"] or len(rows) - len(remaining) != report["replayed"]:
        raise ValueError("Inconsistent replay counts")
    ordered = [[r["id"], r["class"], r["goal_digest"]] for r in rows]
    encoded = json.dumps(ordered, separators=(",", ":")).encode("utf-8")
    return {
        "source_tree": report["source_tree"],
        "total": len(rows),
        "ordered_goals_sha256": hashlib.sha256(encoded).hexdigest(),
        "open": remaining,
    }


def compare(actual, expected, *, require_complete=False):
    for key in ("source_tree", "total", "ordered_goals_sha256"):
        if actual[key] != expected[key]:
            raise ValueError(f"Changed study inventory ({key})")
    reopened = set(actual["open"]) - set(expected["open"])
    if reopened:
        raise ValueError(f"Previously replayed obligations reopened: {sorted(reopened)}")
    closed = set(expected["open"]) - set(actual["open"])
    if closed:
        print(f"Newly replayed: {sorted(closed)}")
    counts = Counter(i.split("#")[0] for i in actual["open"])
    for item, count in sorted(counts.items()):
        print(f"{item} has {count} open assertions")
    if require_complete and actual["open"]:
        raise ValueError(f"Proof coverage incomplete ({len(actual['open'])} open)")
    print(f"Study coverage matched. {len(actual['open'])} obligations remain open.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", required=True, type=Path)
    parser.add_argument("--export", type=Path, help="Keep the sources and coverage.json here")
    parser.add_argument("--require-complete", action="store_true",
                        help="Also fail if any obligation remains open")
    parser.add_argument("--controls", action="store_true",
                        help="Also check fourteen mutations and the deep inline key probe")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-config-") as tmp:
        home = Path(tmp).resolve()
        base = args.export.absolute() if args.export else home / "packages"
        export(base)
        env = dict(PATH="/usr/bin:/bin:/usr/sbin:/sbin", HOME=str(home),
                   ELAN_HOME=str(home / "noelan"), KAMOTSU_EVIDENCE_CACHE="off",
                   KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "5"), RUST_MIN_STACK="16777216")
        if any(shutil.which(t, path=env["PATH"]) for t in ("lean", "elan")):
            raise RuntimeError("Lean or elan visible in the selected tool path")
        report = base / "coverage.json"
        subprocess.run([args.kamotsu.resolve(), "--package", ROOT, "proof-coverage",
                        "--report", report], cwd=base, env=env, check=True)
        compare(summary(json.loads(report.read_bytes())),
                json.loads((HERE / "expected.json").read_bytes()),
                require_complete=args.require_complete)
        if args.controls:
            controls.run(args.kamotsu.resolve(), base, env)


if __name__ == "__main__":
    main()
