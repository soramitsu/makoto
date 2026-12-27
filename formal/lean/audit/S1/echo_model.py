"""Check Echo's specification interpretation against the reviewed release definitions."""
import argparse
from pathlib import Path

import real_goals as real
import released_claims as released


def check(args):
    packet = argparse.Namespace(work=args.claims.resolve(), reviewed=args.reviewed.resolve())
    data = released.packet(packet, "echo")
    rows = released.bind("echo", data, released.package.sources()["Makoto.Prelude"])
    real.require(len(rows) == 233, "unexpected Echo statement count")
    modules = {name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
               for name in ("EchoDecimal", "EchoPort", "EchoModel")}
    targets = ["Makoto.S1.Raw.Full.Goal." + n for n in
               ("EchoDecimal.value", "EchoPort.truth", "EchoModel.sound")]
    tree = args.work.resolve()
    released.replay(tree, args.checked, modules, targets, ["EchoModel"], data[2]["definitions"])
    path = tree / "echo.json"
    path.write_bytes(data[0])
    result = released.machine.execute(tree, ["--run", real.HERE / "EchoModelProbe.lean", path])
    real.require(result == ["Echo definitions matched. 10 changed equations still modeled and all refused."],
                 f"unexpected model probe {result!r}")
    real.require(data == released.packet(packet, "echo") and path.read_bytes() == data[0],
                 "changed Echo release inputs")
    print(*result, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--claims", type=Path, required=True, help="output directory of windows_claims.py")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archives")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    check(parser.parse_args())
