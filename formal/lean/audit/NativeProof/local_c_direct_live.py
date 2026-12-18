"""Compile and run the two C variants. This is a separate check from the Lean derivation."""
import argparse
import hashlib
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import arena_capture
import local_guard_capture as guards
import local_output
import local_submission_capture
import table_cases_c
from retry_c import require


def checked_files(path):
    return {p.name: p.read_bytes() for p in path.glob("*.c")}


def run(history, sources):
    require((history / "process.c").read_bytes() == (sources / "plain/process.c").read_bytes(),
            "wrong C input for this history")
    rows, owners = arena_capture.inputs(history)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    require(len(commands) == 35, "changed history")
    reference = None
    for sanitized in (False, True):
        with TemporaryDirectory(prefix="table-pair-") as tmp:
            base = Path(tmp)
            for label in ("plain", "observed"):
                source = sources / label
                directory = base / label
                shutil.copytree(source, directory)
                arena_capture.build(directory, sanitized, False, fields=True)
                if label == "plain":
                    record, _ = arena_capture.observe(directory, rows, owners, commands, 35, False,
                                                      fields=True, readback=True)
                else:
                    record, _, _, _, marks, decisions = guards.observe(
                        directory, rows, owners, commands, "System", limits=True, readback=True)
                    local_output.observe(directory, rows, record, False)
                    local_submission_capture.attach(directory, record, "System", rows, owners)
                    guards.decode(rows, owners, record, marks, decisions)
                require(checked_files(source) == checked_files(directory), "altered source")
                data = record["reply_bytes"]
                if reference is None:
                    reference = data
                require(len(data) == 5888 and data == reference, "changed reply")
                print("ASan/UBSan" if sanitized else "ordinary", label,
                      len(commands), "commands", len(data), "reply bytes", hashlib.sha256(data).hexdigest())
    require("local_c_eval" not in sys.modules, "unexpected simulator dependency")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sources", type=Path, help="archived directory containing plain and observed C")
    args = parser.parse_args()
    if args.sources is None:
        from local_c_direct import stage_c
        with TemporaryDirectory(prefix="live-c-") as tmp:
            stage_c(Path(tmp), args.history)
            run(args.history, Path(tmp))
    else:
        run(args.history, args.sources)
