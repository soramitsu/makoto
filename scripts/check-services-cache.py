#!/usr/bin/env python3
"""Measure 0.2 proof reuse in disposable, unreviewed local release rehearsals."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from service_releases import private_compiler, release_files

ROOT = Path(__file__).resolve().parents[1]
EDITS = {
    "amount": ('let plus = parse("+5");', 'let plus = parse("+7");'),
    "fees": ("payment_fee(&s, 40, 60)", "payment_fee(&s, 41, 59)"),
    "settlement": ("total(18446744073709551615, 0)", "total(17, 0)"),
    "sorted": ("[4, 1, 3, 1]", "[4, 1, 2, 1]"),
    "split": ("[1, 4, 2, 3]", "[1, 5, 2, 3]"),
    "echo": ('parse_port(b"123456")', 'parse_port(b"1234567")'),
    "router": ('request(GET, b"/nowhere")', 'request(GET, b"/unknown")'),
    "kvstore": ('"nothing"', '"missing"'),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def measure(tool, source, work, name, jobs=1):
    package = work / name
    ignore = shutil.ignore_patterns("target", "Kamotsu.lock")
    shutil.copytree(source / name, package, ignore=ignore)
    if name == "echo":
        shutil.copytree(source / "net", work / "net", ignore=ignore)
    cache = work / (name + "-cache")
    env = dict(os.environ, KAMOTSU_EVIDENCE_CACHE=str(cache), KAMOTSU_JOBS=str(jobs),
               KAMOTSU_WITNESS_CACHE_BYTES=str(256 << 20), ELAN_HOME=str(work / "absent-elan"),
               PATH=str(work / "absent-tools"))

    def run(*args):
        start = time.perf_counter()
        out = subprocess.run([tool, "--message-format", "json", *args], cwd=package, env=env,
                             capture_output=True, encoding="utf-8", input="")
        elapsed = time.perf_counter() - start
        require(out.returncode == 0, f"{name} {args}: {out.stderr[-600:]} {out.stdout[-1500:]}")
        return elapsed, [json.loads(line) for line in out.stdout.splitlines() if line]

    def check(label):
        elapsed, reports = run("check")
        [stats] = [report for report in reports if report["kind"] == "witness-cache"]
        require(stats["profile"] == "makoto-linear/4" and stats["replays"] > 0, stats)
        require(stats["rejected"] == 0 and stats["searches"] + stats["cache_hits"] == stats["replays"], stats)
        print(f"{name} {label}: {elapsed:.3f} s, {stats['searches']} searches, "
              f"{stats['cache_hits']} hits, {stats['replays']} replays", flush=True)
        return stats

    def release(flag, expected_searches):
        _, reports = run("build", "--release", "--unreviewed", flag)
        [stats] = [report for report in reports if report["kind"] == "witness-cache"]
        [built] = [report for report in reports if report["kind"] == "release"]
        require(built["reviewed"] is False, "unexpected reviewer approval")
        require(stats["searches"] == expected_searches and stats["rejected"] == 0, stats)
        directory, artifact, cert = release_files(package, name, built)
        policy = ["--policy", str(package / "Kotowari.toml")] if (package / "Kotowari.toml").exists() else []
        _, reports = run("verify", "--unreviewed", *policy, str(cert), str(artifact))
        [verified] = [report for report in reports if report["kind"] == "verify"]
        require(verified["outcome"] == "accepted" and verified["reviewed"] is False, "verification")
        files = [package / "Kamotsu.lock", package / "target/release", *directory.rglob("*")]
        result = {p.relative_to(package): hashlib.sha256(p.read_bytes()).digest()
                  for p in files if p.is_file()}
        ofuda = json.loads(cert.read_bytes())
        goals = {o["id"]: o["goal"] for o in ofuda["obligations"]}
        require(stats["replays"] == len(goals) == stats["cache_hits"] + expected_searches, stats)
        shutil.rmtree(package / "target")
        return result, ofuda["definitions"], goals

    cold = check("empty cache")
    warm = check("unchanged")
    # Repeated statements even within the first invocation share one search.
    require(cold["searches"] > 0 and warm["cache_hits"] == cold["replays"], "cache reuse")
    require(warm["searches"] == 0 and warm["replays"] == cold["replays"], "warm replay")
    shutil.rmtree(cache)
    first = release("--native-proofs", cold["searches"])
    require(first == release("--locked", 0), "cold and warm release bytes differ")
    files, definitions, original = first
    require(cold["replays"] == len(original), "missing replays in cold check")
    require(cold["searches"] == len(set(original.values())), "cold searches per distinct statement")
    print(f"{name}: {len(files)} identical files including lock, artifact, Ofuda and evidence", flush=True)
    main = package / "src/main.mkt"
    before, after = EDITS[name]
    content = main.read_text(encoding="utf-8")
    # The absent-key test passes the key to delete as a string and repeats it
    # as a byte string in the removed_empty proof. Keep those inputs in sync.
    sites = 2 if name == "kvstore" else 1
    require(content.count(before) == sites, f"{name} edit site changed")
    main.write_text(content.replace(before, after), encoding="utf-8", newline="\n")
    edited = check("one test edited")
    # Rebinding an earlier package's witnesses must give exactly the bytes
    # produced from scratch for this edited source, including the new base.
    rebound = release("--native-proofs", 0)
    # Each edit changes only an executable test body. With the definitions
    # fixed, released goal digests independently identify new statements.
    files, new_definitions, current = rebound
    require(definitions == new_definitions and original.keys() == current.keys(), "edit scope")
    if name == "kvstore":
        changed = {key.rsplit("#", 1)[0] for key in current if current[key] != original[key]}
        require(changed == {"main::delete_of_an_absent_key_reports_false"},
                f"kvstore edit changed statements in {sorted(changed)}")
    expected = len(set(current.values()) - set(original.values()))
    require(0 < expected < len(current), "edit must affect only some goals")
    require(edited["searches"] == expected and edited["replays"] == cold["replays"], edited)
    require(edited["cache_hits"] == cold["replays"] - expected > 0, edited)
    # Disable even sharing among repeated statements within this one invocation.
    env["KAMOTSU_EVIDENCE_CACHE"] = "off"
    require(rebound == release("--locked", len(current)), "post-edit and fresh release bytes differ")
    print(f"{name}: {len(files)} post-edit files match a fresh release", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    tool_name = "kamotsu.exe" if os.name == "nt" else "kamotsu"
    parser.add_argument("--tool", type=Path, default=ROOT / "target/makoto/bin" / tool_name)
    parser.add_argument("--source", type=Path, default=ROOT / "examples/0.2")
    parser.add_argument("--package", choices=EDITS, help="measure one package (default: all)")
    parser.add_argument("--jobs", type=int, default=1, help="proof workers per check and release (default: 1)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="makoto-reuse-") as tmp:
        work = Path(tmp).resolve()
        tool = private_compiler(args.tool, work)
        subprocess.run([tool, "--version"], check=True)
        print("Local rehearsals use --unreviewed and establish no reviewer approval.", flush=True)
        for name in ([args.package] if args.package else EDITS):
            measure(tool, args.source, work, name, args.jobs)


if __name__ == "__main__":
    main()
