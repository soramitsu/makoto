#!/usr/bin/env python3
"""Replay the in-tree services framework libraries and their locked releases.

The default checks library examples and releases. Use --native-examples
to require a checked native comparison for every test and example as well.
The conformance mode builds the JSON, scheduler and HTTP applications in private copies.
The latter opens local loopback sockets. Neither mode measures performance.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from service_releases import private_compiler
from libraries.studies.qualification import isolated_env, qualify_export, require

# Pin the complete linked inventory, including dependency tests and examples.
NETWORK = ["alloc", "io", "net", "thread", "time"]
JOIN = ("spawn_and_join tasks=10000 limit=256 results=20000 "
        "duplicates_or_missing=0 lost=0 running_after=0")
CASES = {
    "serde_json": (4871, 0, 256, ["alloc"], ()),
    "tokio": (1677, 11, 185, NETWORK, ()),
    "actix_web": (6104, 17, 490, NETWORK, ("http1", "tokio")),
}
# These are source-tree hashes and SHA-256 of ordered (id, class, goal)
# records. Review changed obligations by ID before updating either pin.
INVENTORY = {
    "serde_json": ("6065595db5fc27165da48ac1fa8b3372cef7322093826887e5dec7ae27da4ffe",
                   "3bdcb6630def2c969758f2e3cc41f3dae4ecaf746cb77ebf8fbd23c60e54303e"),
    "tokio": ("740acb30db93fb0ec94e41a8649fef20c1bc0a644b10a8d25e2e9b7b22778df5",
              "81a64768415d756b7b4878bc30bc2c13df3f041e60b2281f1b116bc0c9db0fc8"),
    "actix_web": ("95c83423b91722069e48831bba78ce9cf5e95cfbdeadffd64245df74b07fcf35",
                  "00e7ed9232ac9a8927e14ee36f5a3d0a9cce16b226345122985ba7644ae1c2ae"),
}


def inventory(name, receipt):
    source, goals = INVENTORY[name]
    require(receipt["sources"]["tree"] == "sha256:" + source, f"{name} changed source tree")
    rows = [(r["id"], r["class"], r["goal"]) for r in receipt["obligations"]]
    actual = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
    require(actual == goals, f"{name} changed goal inventory {actual}")
    require(receipt["partial"] == [], f"{name} partial functions in release")


def copy_package(src, dest):
    dest.mkdir(parents=True)
    shutil.copyfile(src / "Kamotsu.toml", dest / "Kamotsu.toml")
    shutil.copytree(src / "src", dest / "src")


def tokio_seeds(tool, work, jobs):
    """Exercise the full join-set driver under each reference scheduler seed."""
    src = ROOT / "libraries/tokio"
    original = src / "conformance/sync"
    main = (original / "src/main.mkt").read_text()
    anchor = "let failures: u64 = run_all(10, true);"
    require(main.count(anchor) == 1, "changed Tokio stress entry")
    # Keep the existing worker, task admission, result and exit checks.
    # The other stress tests run separately in the native application.
    main = main.replace(anchor, "let failures: u64 = spawn_and_join(10000, 256, true);")

    def run(seed):
        package = work / f"seed-{seed}" / "tokio"
        app = package / "conformance/sync"
        copy_package(src, package)
        copy_package(original, app)
        (app / "src/main.mkt").write_text(main)
        env = isolated_env(package.parent)
        env["KAMOTSU_EVIDENCE_CACHE"] = str(work / "verified-cache")
        result = subprocess.run([tool, "--package", app, "run", "--sched-seed", str(seed),
                                 "--world", src / "conformance/world.json"],
                                cwd=app, env=env, text=True, capture_output=True)
        require(result.returncode == 0 and result.stdout.splitlines().count(JOIN) == 1,
                f"Tokio seed {seed} failed\n{result.stdout[-500:]}\n{result.stderr[-900:]}")
        print(f"Tokio interpreter seed {seed} passed with 10,000 tasks", flush=True)

    run(0)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(run, range(1, 16)))


def copy_export(work, name):
    export = work / ("export-" + name)
    export.mkdir()
    for module in (name, *CASES[name][-1]):
        copy_package(ROOT / "libraries" / module, export / module)
    return export / name, isolated_env(export)


def copy_application(package):
    name = package.name
    sub = {"serde_json": "", "tokio": "sync", "actix_web": "demo"}[name]
    app = package / "conformance" / sub
    original = ROOT / "libraries" / name / "conformance"
    copy_package(original / sub, app)
    return app


def run_application(name, app, env, *, kamotsu=None):
    original = ROOT / "libraries" / name / "conformance"
    if name == "tokio":
        command = [app / "target/debug/tokio_sync_conformance"]
        markers = [JOIN, "oneshot rounds=1000 delivered=1000 bad=0", "failed_checks 0"]
    elif name == "actix_web":
        command = [sys.executable, "-IB", original / "drive.py", app / "target/debug/actix_web_demo"]
        markers = ["passed 90, failed 0"]
    else:
        require(name == "serde_json" and kamotsu is not None, "expected the JSON conformance tool")
        shutil.copyfile(original / "compare.py", app / "compare.py")
        command = [sys.executable, "-IB", app / "compare.py", "--backend", "native",
                   "--skip-build", "--kamotsu", kamotsu]
        markers = ["native: 7575 records agree (1259 documents: 806 accepted, 453 refused; 11 exact-object cases; 10 Rust known answers)"]
    result = subprocess.run(command, cwd=app, env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    lines = result.stdout.splitlines()
    for required in markers:
        require(lines.count(required) == 1, f"{name} expected one result {required!r}")
    if name == "tokio":
        channels = [line for line in lines if line.startswith("channel ")]
        require(len(channels) == 1 and re.fullmatch(
            r"channel producers=16 sent_each=2000 received=32000 out_of_order=0 "
            r"max_queued=[0-8] cap=8 send_failures=0", channels[0]), "Tokio channel mismatch")


def qualify(tool, work, name, apps, *, native_examples=False):
    goals, tests, examples, capabilities, _ = CASES[name]
    package, env = copy_export(work, name)
    export = package.parent
    if apps:
        app = copy_application(package)
        subprocess.run([tool, "--package", app, "build"], cwd=app, env=env, check=True)
        return run_application(name, app, env, kamotsu=tool)
    policy = export / "Kotowari.toml"
    policy.write_text("[capabilities]\nallow = " + json.dumps(capabilities) + "\n")
    world = None
    if name != "serde_json":
        world = export / "world.json"
        shutil.copyfile(ROOT / "libraries" / name / "conformance/world.json", world)
    # Keep isolated_env's cache disabled for both builds and both verifications.
    report = qualify_export(tool, package, env, goals=goals, cases=tests + examples,
                            profile="makoto-linear/4", capabilities=capabilities,
                            native=native_examples or name == "serde_json", sanitize=False, world=world,
                            policy=policy, case_counts=(tests, examples))
    receipt = json.loads((package / "target/release" / (name + ".ofuda")).read_bytes())
    inventory(name, receipt)
    print(f"{name} source tree {report['source_tree']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/makoto/bin/kamotsu")
    parser.add_argument("--package", choices=CASES)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--conformance", action="store_true",
                      help="run the native application corpora instead of the library releases")
    mode.add_argument("--native-examples", action="store_true",
                      help="require the full library suite in both interpreter and checked native mode")
    mode.add_argument("--tokio-seeds", action="store_true",
                      help="run the 10,000-task Tokio join test with interpreter seeds 0 through 15")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                        help="concurrent interpreter seeds after the first run")
    args = parser.parse_args()
    if args.tokio_seeds and args.package not in (None, "tokio"):
        parser.error("--tokio-seeds only applies to tokio")
    with tempfile.TemporaryDirectory(prefix="makoto-frameworks-") as tmp:
        work = Path(tmp).resolve()
        tool = private_compiler(args.kamotsu, work)
        if args.tokio_seeds:
            return tokio_seeds(tool, work, args.jobs)
        for name in ([args.package] if args.package else CASES):
            qualify(tool, work, name, args.conformance, native_examples=args.native_examples)


if __name__ == "__main__":
    main()
