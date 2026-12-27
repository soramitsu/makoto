"""Replay the decoded Windows Echo mutex callback and scheduler proofs."""
import argparse
import json
from pathlib import Path

import data_cert as cert
import data_package
import gate
import real_goals as real


def check(tree, checked):
    sources = gate.sources(["Stacks"])
    modules = ["CallNesting", "StatsRefinement", "EchoLock", "EchoLockTasks", "EchoLockCore",
               "EchoLockContext", "EchoLockReplay", "EchoLockTrace"]
    sources.update({n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in modules})
    prior = cert.machine.closure(data_package.sources(), ["DataCallRun", "DataBytes", "DataStaticType"])
    for n in sources.keys() & prior.keys():
        real.require(sources[n] == prior[n], "inconsistent dependency " + n)
    cert.machine.load_dependencies(tree, [checked.resolve()],
                                   {n: v for n, v in prior.items() if n not in sources})
    cert.machine.replay(tree, sources, 2)
    targets = ("siteExact", "callback", "captured", "borrowed", "evidence", "fire",
               "wrongCell", "published", "allowed", "sequence", "fromBytes", "waitOnce",
               "acquire", "Context.replay", "synchronized", "invariant", "serial",
               "checkedCell", "preserved")
    audit = cert.machine.scalar.verified.theorem_audit(
        modules, ["Makoto.S1.Raw.Nesting.step"] + ["Makoto.S1.EchoLock." + t for t in targets], ["EchoLockReplay", "EchoLockTrace"])
    print(*cert.machine.execute(tree, ["--stdin"], audit), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    args = parser.parse_args()
    path = (args.inputs / "echo.json").resolve()
    obs = real.read(path.with_suffix(".ukehi"))
    doc = json.loads(real.released_bytes("echo", args), object_pairs_hook=real.unique)
    real.release("echo", obs, doc)
    real.require(obs["core"] == cert.identity.tagged("core", path.read_bytes()), "different Echo Core")
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    check(tree, args.checked)
    expected = {
        "EchoLockProbe": "echo: lock at 47, 288 callback runs, 2 orders and 13 refusals OK",
        "EchoLockReplayProbe": "echo: 4 unlock replays and 8 budget refusals OK",
    }
    for module, result in expected.items():
        output = cert.machine.execute(tree, ["--run", real.HERE / (module + ".lean"), path])
        real.require(output == [result], f"unexpected {module} results {output!r}")
        print(*output, sep="\n")


if __name__ == "__main__":
    main()
