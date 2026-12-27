"""Relate the decoded Echo parser and specification table to the reviewed release."""
import argparse
from pathlib import Path

import real_goals as real
import released_claims as released


MODULES = (
    "DataGoalExtend", "DataCallExtend", "EchoDecimal", "EchoPort", "EchoModel", "EchoValues",
    "EchoParse", "EchoParseRun", "EchoParseOriginal", "EchoParseBytes",
)
GOAL = "Makoto.S1.Raw.Full.Goal."
PROBES = {
    "EchoModelProbe": "Echo definitions matched. 10 changed equations still modeled and all refused.",
    "EchoParseProbe": "Echo parser matched 40 goals, 10 controls and 268 inputs on both programs.",
}


def check(args):
    packet = argparse.Namespace(work=args.claims.resolve(), reviewed=args.reviewed.resolve())
    data = released.packet(packet, "echo")
    rows = released.bind("echo", data, released.package.sources()["Makoto.Prelude"])
    real.require(len(rows) == 233, "unexpected Echo statement count")
    modules = {name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    targets = [GOAL + n for n in (
        "Obligation.withTypes", "EchoDecimal.value", "EchoPort.truth", "EchoModel.sound",
        "EchoParse.promises_iff", "EchoParse.total", "EchoParse.totalOriginal", "EchoParse.fromBytes",
    )]
    targets.append("Makoto.S1.Raw.Full.Calls.Extend.enter")
    tree = args.work.resolve()
    released.replay(tree, args.checked, modules, targets, ["EchoParseBytes"], data[2]["definitions"])
    path = tree / "echo.json"
    path.write_bytes(data[0])
    for name, expected in PROBES.items():
        result = released.machine.execute(tree, ["--run", real.HERE / (name + ".lean"), path])
        real.require(result == [expected], f"unexpected {name} output {result!r}")
        real.require(path.read_bytes() == data[0], "changed Echo Core")
        print(*result, sep="\n")
    real.require(data == released.packet(packet, "echo"), "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--claims", type=Path, required=True, help="output directory of windows_claims.py")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archives")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    check(parser.parse_args())
