"""Replay payload ownership across calls and every prefix of the direct C run."""
import argparse
import json
from pathlib import Path

from get_allocation import require
from linked_goals import prove_module
import payload_c
import payload_fixture
import payload_observe
import payload_replay

HERE = Path(__file__).resolve().parent
MODULES = (
    "PayloadC", "PayloadInput", "PayloadPool", "PayloadEdits", "PayloadRead",
    "PayloadFlow", "PayloadPredict", "PayloadLocal", "PayloadBalance", "PayloadStep",
    "PayloadReply", "PayloadReturn", "PayloadCall", "PayloadHistory", "PayloadCleanup",
    "PayloadFixture", "PayloadReplay", "PayloadObserved", "PayloadInterleave", "PayloadLedger",
)


def capture(work, sanitize):
    rows = json.loads((work / "table_cases.json").read_bytes())
    report = payload_observe.check(work / "process.c", rows, sanitize)
    return (json.dumps(report, separators=(",", ":")) + "\n").encode("ascii")


def sources(work):
    raw = (work / "process.c").read_bytes()
    rows = json.loads((work / "table_cases.json").read_bytes())
    report = json.loads((work / "payload_owners.json").read_bytes())
    payload_observe.validate(rows, report)
    generated = {
        "PayloadC": payload_c.render(raw),
        "PayloadFixture": payload_fixture.render(rows, report),
        "PayloadReplay": payload_replay.render(rows, report),
        "PayloadLedger": payload_replay.ledger(rows, report),
    }
    for name in MODULES:
        text = generated[name] if name in generated else (HERE / f"{name}.lean.inc").read_text(encoding="utf-8")
        yield name, text


def check(work, env, sanitize):
    (work / "payload_owners.json").write_bytes(capture(work, sanitize))
    for name, source in sources(work):
        prove_module(work, name, "", source, env)
        print(f"{name} passed Lean and leanchecker.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True, metavar="DIR",
                        help="export produced by kvstore_controls.py --export-history")
    parser.add_argument("--sanitize", action="store_true", help="enable ASan and UBSan")
    args = parser.parse_args()
    require(capture(args.history, args.sanitize) == (args.history / "payload_owners.json").read_bytes(),
            "changed C payload trace")
