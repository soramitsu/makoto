"""Replay the Files entry and its ordinary comparison on the released program."""

from host_call_audit import COMMON, arguments, replay

MODULES = (
    *COMMON,
    "HostScalarEdge", "HostValueTiming", "HostValueAction",
    "HostTimedValue", "HostValueChecks", "HostFilesRules", "HostFilesRows", "HostFilesRun",
)
TARGETS = (
    "IntegerEntry.integerResult", "Sequence.withEdge", "Wrapper.standardCall", "Wrapper.valueCall",
    "Sequence.valued", "Sequence.valueAction", "Sequence.valueBound", "Sequence.timedValueStep",
    "Sequence.valueChecks", "FilesRows.justified", "FilesRows.checked", "FilesRows.runs", "FilesRows.certified",
)
PROBES = {
    "HostFilesProbe": (
        "Files 6 and 5, 8 + 1 checked rows, 9 false claims, 26 missing premises, "
        "shifted read and changed equality rejected"
    ),
    "HostFilesInvoke": (
        "Files 256 byte arguments, 6 bypasses, 262 exact returns, 524 short budgets, "
        "256 depth limits, 2090 invalid replies rejected"
    ),
}


def check(args):
    replay(args, "files", MODULES, "HostFilesRun", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
