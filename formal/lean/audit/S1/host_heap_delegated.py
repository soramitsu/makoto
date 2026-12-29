"""Replay public package entries and transfers to private Shared recipients."""

import argparse
import subprocess
from pathlib import Path

import host_box
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostHeapDelegatedPackage"
TARGETS = (
    "chosen", "locate", "transfer", "handoff", "individual",
    "classify", "external", "coverage", "fromBytes",
)
EXPECTED = "Shared package, 8 standalone entries, 1 private recipient, 26 returns and 19 edits rejected"


def sample(tree, compiler):
    package = tree / "delegated"
    (package / "src").mkdir(parents=True)
    files = {
        package / "Kamotsu.toml": host_box.MANIFEST.format(name="delegated").encode("utf-8"),
        package / "src/main.mkt": (real.HERE / "HostHeapDelegated.mkt").read_bytes(),
        package / "src/main.spec.mkt": (real.HERE / "HostHeapDelegated.spec.mkt").read_bytes(),
    }
    for path, data in files.items():
        path.write_bytes(data)
    raw = subprocess.run([compiler, "emit-core", package], cwd=tree, check=True,
                         stdout=subprocess.PIPE).stdout
    real.require(all(path.read_bytes() == data for path, data in files.items()),
                 "fixture changed during compilation")
    core = tree / "delegated.json"
    core.write_bytes(raw.removesuffix(b"\r\n").removesuffix(b"\n"))
    return core


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["HostHeapHandoffEntry"])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    pending = {key: text for key, text in sources.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = ["Makoto.S1.HostReserve.Shared.Delegated." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    host_box.prepare_core_stack()
    core = sample(tree, args.compiler.resolve(strict=True))
    raw = core.read_bytes()
    output = machine.execute(tree, ["--run", real.HERE / "HostHeapDelegatedProbe.lean", core])
    real.require(output == [EXPECTED] and core.read_bytes() == raw,
                 f"unexpected shared package result {output!r}")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--compiler", type=Path, required=True, help="makotoc executable")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_handoff.py output")
    check(parser.parse_args())
