#!/usr/bin/env python3
"""Compare and independently verify both native profiles on the NiuePay source libraries.

Run with Python 3.11+ on a trusted checkout. The driver reads the manifests and
source trees only. All compilation, locks, releases and rebuilds are temporary.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from service_releases import private_compiler


PACKAGES = (
    "calendar", "client_ip", "ct_compare", "failure_limit", "limits", "locale",
    "money/amount", "money/reconciliation", "money/retail_fee", "otp", "selectors",
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(tool, package, *args):
    process = subprocess.run(
        [tool, "--message-format", "json", *args], cwd=package,
        text=True, capture_output=True, check=False,
    )
    require(process.returncode == 0, f"{package.name} {args}\n{process.stderr}\n{process.stdout[-1500:]}")
    return [json.loads(line) for line in process.stdout.splitlines() if line]


def report(messages, kind):
    [row] = [message for message in messages if message["kind"] == kind]
    return row


def snapshot(package):
    release = package / "target/release"
    files = [package / "Kamotsu.lock", *release.rglob("*")]
    return {str(p.relative_to(package)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in files if p.is_file()}


def qualify(tool, source, destination, profile):
    destination.mkdir()
    manifest = (source / "Kamotsu.toml").read_text(encoding="utf-8")
    data = tomllib.loads(manifest)
    name = data["package"]["name"]
    require("library" in data and not data.get("dependencies"), f"{source} needs a standalone library")
    for key, old, new in (("makoto", "0.1.0", "0.2.0"),
                          ("proof_profile", "makoto-linear/3", "makoto-linear/4")):
        literal = f'{key} = "{old}"'
        require(data["toolchain"][key] == old and manifest.count(literal) == 1, f"unexpected {key} in {name}")
        if profile == 4:
            manifest = manifest.replace(literal, f'{key} = "{new}"')
    (destination / "Kamotsu.toml").write_text(manifest, encoding="utf-8")
    for directory in ("src", "proofs"):
        if (source / directory).is_dir():
            shutil.copytree(source / directory, destination / directory)
    if (source / "Kotowari.toml").exists():
        shutil.copyfile(source / "Kotowari.toml", destination / "Kotowari.toml")
    coverage = report(run(tool, destination, "proof-coverage"), "proof-coverage")
    rows = [(o["id"], o["class"], o["replayed"]) for o in coverage["obligations"]]
    require(rows and len({row[0] for row in rows}) == len(rows) == coverage["total"], f"{name} goal IDs")
    require(not coverage["definition_admission_error"] and all(row[2] for row in rows),
            f"{name} /{profile} open goals {[r[0] for r in rows if not r[2]][:5]}")
    release = destination / "target/release"
    artifact = release / name
    cert = artifact.with_suffix(".ofuda")
    for mode in ("--native-proofs", "--locked"):
        run(tool, destination, "build", "--release", "--unreviewed", mode)
        evidence = json.loads(cert.read_bytes())
        require(evidence["toolchain"]["saniwa_profile"] == f"makoto-linear/{profile}", f"{name} profile")
        require([o["id"] for o in evidence["obligations"]] == [row[0] for row in rows], f"{name} release goals")
        result = report(run(tool, destination, "verify", "--unreviewed", cert, artifact), "verify")
        require(result["outcome"] == "accepted", f"{name} independent verification failed")
        if mode == "--native-proofs":
            files = snapshot(destination)
            shutil.rmtree(destination / "target")
        else:
            require(snapshot(destination) == files, f"{name} locked rebuild differs")
    return rows, evidence["core"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="path to niue-payments/niue-makoto")
    parser.add_argument("--tool", type=Path, default=Path("target/makoto/bin/kamotsu" + (".exe" if os.name == "nt" else "")))
    parser.add_argument("--jobs", type=int, default=1, help="number of independent libraries to process at once")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="niuepay-check-") as tmp:
        work = Path(tmp)
        tool = private_compiler(args.tool, work)
        subprocess.run([tool, "--version"], check=True)
        def compare(package):
            source = args.source / package
            before, after = [qualify(tool, source, work / f"{source.name}-{v}", v) for v in (3, 4)]
            # Explicitly changing the language version can change the order of
            # temporaries at a match. Verify both artifacts and show both digests.
            same = before[1] == after[1]
            print(f"{package:<24} {len(after[0]):>4}  {before[1]}  {('same' if same else after[1])}", flush=True)
            require(before[0] == after[0], f"{package} changed ordered obligation IDs, classes or status")
            return len(after[0]), same

        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            checks = list(executor.map(compare, PACKAGES))
        total = sum(n for n, _ in checks)
        equal = sum(same for _, same in checks)
        print(f"{len(checks)} libraries, {total} obligations per profile, all locked rebuilds identical")
        print(f"{equal} libraries also have identical Core across the two language versions")


if __name__ == "__main__":
    main()
