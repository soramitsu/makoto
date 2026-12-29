"""Replay Windows goal correspondence, calls, heap budgets and entry safety from source.

Use a fresh directory and a single target's reviewed release and provider packets.
See entries/entries.json for the entry slots outside this safety proof.
"""

import argparse
import shutil
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

import host_reserve
import real_goals

HERE = Path(__file__).resolve().parent
# Import roots for the Windows question, subset and stack audits. Their children
# check the source of each reused module against their own import closure.
ROOTS = (
    "DataExampleTranscript", "DataLemmaQuestions", "DataSpecQuestions",
    "HostFlowAssign", "HostFlowBranch", "HostFlowDrive", "HostFlowSelection",
    "HostHeapContracts", "HostStackConsole", "HostStackFixed", "HostStackReturn",
)


def sources():
    modules = {}
    for root in ROOTS:
        for name, source in host_reserve.sources(root).items():
            if modules.setdefault(name, source) != source:
                raise ValueError(f"conflicting source {name}")
    return modules


def inputs(args):
    compiler = sha256(args.compiler.read_bytes()).digest()
    packets = [sha256(real_goals.released_bytes(name, args)).digest()
               for name in real_goals.SUITES["windows-release"]]
    return compiler, packets


def check(args):
    missing = [name for name in ("lean", "leanchecker", "cargo") if not shutil.which(name)]
    if missing:
        raise ValueError("missing from PATH for the Windows safety replay: " + ", ".join(missing))
    work = args.work.resolve()
    compiler = args.compiler.resolve(strict=True)
    reviewed = args.reviewed.resolve(strict=True)
    provider = args.provider.resolve(strict=True)
    identity = inputs(args)
    jobs = ("--jobs", str(args.jobs))
    releases = ("--reviewed", reviewed, "--provider", provider)
    transcripts = ("--inputs", work / "questions/inputs", *releases)
    work.mkdir()
    cache = work / "cache"
    cache.mkdir()
    version = (real_goals.ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    lean = subprocess.check_output(["lean", "--version"], cwd=cache, text=True)
    if not lean.startswith(f"Lean (version {version},"):
        raise ValueError(f"expected Lean {version}")
    modules = sources()
    print(f"Rebuilding {len(modules)} Lean prerequisites.", flush=True)
    host_reserve.machine.replay(cache, modules, args.jobs)

    def run(script, destination, *options):
        print(f"Running {script}", flush=True)
        subprocess.run([sys.executable, "-Bu", HERE / script, "--work", work / destination, *options],
                       check=True)

    run("real_goals.py", "questions", "--suite", "windows-release", "--makotoc", compiler,
        "--lean-cache", cache, "--host-questions", "--declarations", "--print-controls",
        "--require-all", *releases, *jobs)
    run("data_subset.py", "subset", "--checked", cache, *transcripts)
    run("call_obligations.py", "calls", "--checked", work / "subset", *transcripts, *jobs)
    for stage, parent in (
        ("stack", "cache"), ("bounds", "stack"), ("shared", "bounds"),
        ("alias", "shared"), ("handoff", "alias"), ("delegated", "handoff"),
    ):
        run(f"host_heap_{stage}.py", stage, "--proof", work / parent, "--compiler", compiler, *jobs)
    run("entry_safety.py", "entries", "--calls", work / "calls", "--stack", work / "stack", *transcripts)
    if identity != inputs(args) or sources() != modules:
        raise ValueError("compiler, release inputs or prerequisite sources changed during replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for all proofs and reports")
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows release zips")
    parser.add_argument("--provider", type=Path, required=True, help="provider zips from the same Windows target")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    check(args)
