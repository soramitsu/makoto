"""Replay the original Echo counter test with its complete direct call graph."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import gate
import real_goals as real

MODULES = """EchoRecordBase EchoRecordShape EchoRecordData EchoRecordOps EchoRecordCounter
EchoRecordRun EchoRecordLogic EchoRecordRule EchoRecordTable StatsCounterSpec StatsCounterLoan
StatsCounterAssertion StatsCounterGenerate StatsCounterRule
EchoRecordDrive EchoRecordFrame EchoRecordReturn EchoRecordCall EchoRecordSafe EchoRecordSchedule""".split()


def read_modules(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def replay(tree, lock, consumer):
    sources = data_package.sources()
    sources.update(gate.sources(["Stacks"]))
    sources.update(read_modules("""
        EchoLock EchoLockTasks EchoLockCore CallNesting EchoLockContext EchoLockReplay EchoLockTrace StatsRefinement StatsRefinementTerms
        StatsConstructor StatsConstructorLogic StatsConstructorChecked StatsConstructorRun
        StatsConstructorVerdict StatsConstructorBridge StatsConstructorStack StatsConstructorPackage
        StatsConsumerBind""".split()))
    modules = read_modules(MODULES)
    used = cert.machine.closure(sources | modules, ["EchoRecordTable", "EchoRecordSchedule"])
    real.require(modules.keys() <= used.keys(), "detached counter module")
    prior = {n: v for n, v in used.items() if n not in modules}
    cert.machine.load_dependencies(tree, [lock.resolve(), consumer.resolve()], prior)
    cert.machine.replay(tree, modules, 2)
    print(*cert.machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--lock", type=Path, required=True, help="trusted echo_lock.py proof directory")
    parser.add_argument("--consumer", type=Path, required=True, help="trusted stats_consumer.py proof directory")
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
    replay(tree, args.lock, args.consumer)
    result = cert.machine.execute(tree, ["--run", real.HERE / "EchoRecordProbe.lean", path])
    real.require(result == [
        "echo: 256 bounded callback executions, 3 wrapper and site refusals OK",
        "echo: 3 closed bodies, 4 exclusive updates, 10 body, 9 table and 4 execution or byte refusals OK"],
                 f"unexpected counter observer result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()
