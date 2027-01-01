#!/usr/bin/env python3
"""Measure native checking and review of proposed edits to a standalone package.

The default workload makes two edits to transfer in disposable copies. With
--attempt, supply an ordered series of real candidate directories instead.
Only the built-in workload has a predetermined expected outcome.
"""
import argparse
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def run(binary, package, *args):
    start = time.perf_counter()
    p = subprocess.run([binary, "--message-format", "json", "--package", package, *args],
                       capture_output=True, text=True)
    duration = round(1000 * (time.perf_counter() - start), 3)
    if p.returncode not in (0, 1, 3, 4):
        raise RuntimeError(f"{args} exited {p.returncode}: {p.stderr or p.stdout}")
    rows = [json.loads(line) for line in (p.stdout + "\n" + p.stderr).splitlines() if line.strip()]
    codes = [r["code"] for r in rows if r["kind"] == "diagnostic"]
    return ({"exit": p.returncode, "ms": duration, "diagnostics": codes},
            {r["kind"]: r for r in rows})


def copy(src, dst):
    # Keep the package's own proof sources, discard build state and legacy
    # proof locks. Never modify, release or execute the original package.
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(
        ".git", "target", "Kamotsu.lock"), symlinks=True)
    if not (dst / "Kamotsu.toml").is_file() or any(f.is_symlink() for f in dst.rglob("*")):
        raise ValueError(f"expected a standalone package without symlinks in {src}")
    return dst


def edit(path, before, after):
    source = path.read_text(encoding="utf-8")
    if source.count(before) != 1:
        raise ValueError(f"{path} lacks a unique {before!r}")
    path.write_text(source.replace(before, after), encoding="utf-8")


def workload(tmp, base):
    impl = copy(base, tmp / "implementation")
    edit(impl / "src/bank.mkt", "from < amount", "from <= amount")
    both = copy(impl, tmp / "both")
    edit(both / "src/bank.spec.mkt", "old(from) >= amount", "old(from) > amount")
    return [impl, both]


def details(rows):
    goals = rows["proof-coverage"]["obligations"]
    index = {g["id"]: g for g in goals}
    if len(index) != len(goals):
        raise ValueError("duplicate obligation ID")
    return index


def release_timings(binary, pkg):
    default, _ = run(binary, pkg, "build", "--release", "--native-proofs")
    build, records = run(binary, pkg, "build", "--release", "--native-proofs", "--unreviewed")
    timings = {"default_release": default, "release": build, "verification": None}
    if build["exit"] == 0:
        release = records["release"]
        root = Path(release["generation"])
        name = release["package"]
        artifact = root / name
        if os.name == "nt" and not artifact.is_file():
            artifact = root / (name + ".exe")
        cert = root / (name + ".ofuda")
        timings["default_verification"], _ = run(binary, pkg, "verify", cert, artifact)
        verify, rows = run(binary, pkg, "verify", "--unreviewed", cert, artifact)
        verify["reviewed"] = rows.get("verify", {}).get("reviewed")
        verify["outcome"] = rows.get("verify", {}).get("outcome")
        timings["verification"] = verify
    return timings


def measure(binary, base, candidates, releases):
    baseline, records = run(binary, base, "check")
    if baseline["exit"] or not records["check"]["review_digest"]:
        raise ValueError(f"baseline must pass and expose a sealed review identity: {baseline}")
    pin = records["check"]["review_digest"]
    repeat, _ = run(binary, base, "check", "--expect-review", pin)
    if repeat["exit"]:
        raise ValueError("reviewed baseline did not reproduce")
    source = details(run(binary, base, "proof-coverage")[1])
    timings = release_timings(binary, base) if releases else {}
    attempts = []
    for i, candidate in enumerate(candidates, 1):
        check, _ = run(binary, candidate, "check")
        pin_check, _ = run(binary, candidate, "check", "--expect-review", pin)
        _, review = run(binary, candidate, "review")
        digest = review.get("review", {}).get("digest")
        trial = {"attempt": i, "check": check, "pinned_check": pin_check,
                 "specification_changed": None if not digest else digest != pin}
        _, coverage = run(binary, candidate, "proof-coverage")
        if "proof-coverage" in coverage:
            new = details(coverage)
            trial.update(
                added=sorted(new.keys() - source.keys()), removed=sorted(source.keys() - new.keys()),
                changed_goals=sorted(k for k in source.keys() & new.keys()
                                     if source[k]["goal_digest"] != new[k]["goal_digest"]),
                open=[k for k, g in new.items() if not g["replayed"]],
                reopened=[k for k, g in new.items() if not g["replayed"]
                          and k in source and source[k]["replayed"]])
        if check["exit"] == 0:
            comparison, entries = run(binary, candidate, "compat", "--from", str(base),
                                      "--to", str(candidate))
            row = entries.get("compat", {})
            trial.update(comparison=comparison, compatibility=row.get("verdict", "unknown"),
                         counterexample=row.get("counterexample"))
            if releases:
                trial.update(release_timings(binary, candidate))
        attempts.append(trial)
    return {**timings, "review": pin, "obligations": len(source), "first_check": baseline,
            "repeated_pinned_check": repeat, "attempts": attempts,
            "failed_checks": sum(r["check"]["exit"] != 0 for r in attempts),
            "specification_changes": sum(r["specification_changed"] is True for r in attempts),
            "unreadable_specifications": sum(r["specification_changed"] is None for r in attempts),
            "rejected_by_pin": sum("O0915" in r["pinned_check"]["diagnostics"] for r in attempts)}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--kamotsu", type=Path, default=ROOT / "target/makoto/bin/kamotsu")
    cli.add_argument("--baseline", type=Path)
    cli.add_argument("--attempt", action="append", type=Path)
    cli.add_argument("--human-review-seconds", type=float)
    cli.add_argument("--release", action="store_true",
                     help="time native release and independent verification in disposable copies")
    args = cli.parse_args()
    seconds = args.human_review_seconds
    if seconds is not None and (seconds < 0 or not math.isfinite(seconds)):
        cli.error("human review time must be finite and nonnegative")
    if bool(args.attempt) != bool(args.baseline):
        cli.error("provide both --baseline and one or more --attempt paths")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        os.environ.update(XDG_CACHE_HOME=str(tmp / "cache"), ELAN_HOME=str(tmp / "elan"),
                          KAMOTSU_EVIDENCE_CACHE=str(tmp / "witnesses"))
        base = copy(args.baseline or ROOT / "examples/transfer", tmp / "baseline")
        candidates = ([copy(src, tmp / f"candidate-{i}") for i, src in enumerate(args.attempt)]
                      if args.attempt else workload(tmp, base))
        report = measure(args.kamotsu.resolve(), base, candidates, args.release)
        report.update(workload="submitted" if args.attempt else "transfer-control",
                      human_review_seconds=seconds)
        print(json.dumps(report, indent=2))
        if not args.attempt:
            code, both = report["attempts"]
            if args.release:
                for result in (report, both):
                    for gate in ("default_release", "default_verification"):
                        if result[gate]["exit"] != 1 or "O0915" not in result[gate]["diagnostics"]:
                            raise SystemExit(f"{gate} accepted a missing review")
                    if not result["verification"] or result["verification"]["outcome"] != "accepted" or result["verification"]["reviewed"] is not False:
                        raise SystemExit("transfer release verification regression")
            if not (code["reopened"] and "K0201" in code["check"]["diagnostics"]
                    and code["specification_changed"] is False
                    and both["check"]["exit"] == 0 and both["specification_changed"]
                    and "O0915" in both["pinned_check"]["diagnostics"]
                    and both["compatibility"] == "incompatible" and both["counterexample"]
                    and both["changed_goals"] and not (both["added"] or both["removed"] or both["open"])):
                raise SystemExit("transfer review regression")


if __name__ == "__main__":
    main()
