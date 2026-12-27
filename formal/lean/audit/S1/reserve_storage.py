"""Reobserve direct vector reservation and replay the process storage refinement."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check
import production
from check import AUDIT

HERE = Path(__file__).resolve().parent
BRIDGE = "HeapReserve HeapStorage HeapLifetime".split()
CORE = "Control Rules Soundness Heap Allocations SchemaSyntax Schema".split()
CONCLUSIONS = ["Heap.Contracts.Fixture.reserveSite"] + [
    "Heap.Reservation." + name for name in """
    formed planEq sameRun exactReply stale dead fits changed preserve concrete
    header next conforms history atPosition permanent released linkedHistory
    readSlot historyReads byteHistory
    Controls.eligible Controls.sameAddress Controls.retry Controls.noAttempt Controls.zeroRoom
    """.split()
] + [
    "Heap.Reservation.Owners." + name for name in """
    separated unchanged noAttempt denied stepSafe historySafe outside retired afterRelease
    reads exclusive Controls.overlap Controls.selfOverlap Controls.wrap Controls.interleaved
    Controls.reuse
    """.split()
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--kamotsu", type=Path, help="verify the direct wrappers and refusal controls")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 6))
    args = parser.parse_args()
    tool = args.kamotsu.resolve(strict=True) if args.kamotsu else None
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    check.inventory(True, tool)
    # Use the qualified AxiomCheck name throughout, including the two
    # existing native reserve proofs. Importing both names would load
    # the same declaration twice into a single Lean environment.
    support = [name for name in check.SUPPORT if name != "AxiomCheck"]
    for module in ("AxiomCheck", "ByteReserve", "WideReserve"):
        name = "audit.NativeProof." + module
        check.SUPPORT[name] = HERE.parent / "NativeProof" / (module + ".lean")
        support.append(name)
    with TemporaryDirectory(prefix="s1-reserve-") as tmp:
        directory = Path(tmp)
        check.prepare(directory, support, CORE + AUDIT["heap_modules"] + BRIDGE, args.jobs)
        production.standalone_heap(directory, args.release, tool)
        with (directory / "HeapCalls.lean").open("a", encoding="utf-8") as out:
            out.write((HERE / "ReserveSite.lean.inc").read_text(encoding="utf-8"))
        check.replay(directory, "HeapCalls")
        check.prepare(directory, [], [
            "HeapSequence", "HeapReadback", "HeapOwners", "HeapOwnersControls",
        ], 1)
        check.audit(directory, ["audit.NativeProof.AxiomCheck", "HeapOwnersControls"],
                    AUDIT["heap_names"] + AUDIT["heap_controls"] + CONCLUSIONS)


if __name__ == "__main__":
    main()
