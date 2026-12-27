"""Replay the Files program from its entry through both callees."""

from host_call_audit import COMMON, arguments, replay

MODULES = (
    *COMMON,
    "HostScalarEdge", "HostValueTiming", "HostValueAction",
    "HostTimedValue", "HostValueChecks", "HostFilesRules", "HostFilesRows", "HostFilesRun",
    "HostNullaryEdge", "HostNullaryStep", "HostNullaryReturn", "HostNestedState", "HostNestedLocal",
    "HostNestedValue", "HostNestedPlan", "HostNestedControl", "HostNestedConsole",
    "HostNestedDispatch", "HostNestedWork", "HostNestedChecks",
    "HostFilesMainRows", "HostFilesMainRun", "HostFilesCover", "HostFilesExpected", "HostFilesSource",
    "DataExampleGoals", "DataExampleTranscript", "DataScalarExamples", "HostFilesExamples",
    "HostFilesWhole", "HostFilesRelease",
)
TARGETS = (
    "IntegerEntry.integerResult", "Sequence.withEdge", "Wrapper.standardCall", "Wrapper.valueCall",
    "Sequence.valued", "Sequence.valueAction", "Sequence.valueBound", "Sequence.timedValueStep",
    "Sequence.valueChecks", "FilesRows.justified", "FilesRows.checked", "FilesRows.runs", "FilesRows.certified",
    "Sequence.nullaryBoot", "Wrapper.nullaryCall", "Sequence.nullaryStep", "Sequence.nullaryReturn",
    "Sequence.Nested.checked", "Sequence.Nested.ordinaryStep", "Sequence.Nested.timedValueStep",
    "Sequence.Nested.host", "Sequence.Nested.branch", "Sequence.Nested.pop", "Sequence.Nested.deliver",
    "Sequence.Nested.consoleStep", "Sequence.Nested.dispatch",
    "Sequence.Nested.work", "Sequence.nestedChecks", "FilesMainRows.checked", "FilesMainRows.runs",
    "FilesMainRows.certified", "FilesRows.Expected.initial", "FilesRows.Expected.runs",
    "FilesCover.verified", "FilesCover.certified", "FilesCover.packageCorrect",
    "FilesCover.sourceCorrect", "FilesCover.requires", "FilesCover.Uniform.whole",
    "FilesExamples.checked", "FilesExamples.Row.runs", "FilesRelease.certified",
)
PROBES = {
    "HostFilesExpectedProbe": (
        "Files expected 256 byte returns, 512 short budgets, 9 declaration or body edits, 6 argument controls"
    ),
    "HostFilesExamplesProbe": (
        "Files 12 body and 4 declaration questions, 2 example returns, 7 false and 5 changed true declarations"
    ),
    "HostFilesCoverProbe": "Accepted Files and rejected 24 table edits.",
    "HostFilesProbe": (
        "Files 6 and 5, 8 + 1 checked rows, 9 false claims, 26 missing premises, "
        "shifted read and changed equality rejected"
    ),
    "HostFilesInvoke": (
        "Files 256 byte arguments, 6 bypasses, 262 exact returns, 524 short budgets, "
        "256 depth limits, 2090 invalid replies rejected"
    ),
    "HostFilesMainProbe": (
        "Files entry 7 and callees 6, 5, 12 checked rows, 3 false claims, 11 missing premises, "
        "4 program edits, 12 call changes and an extra byte rejected"
    ),
    "HostFilesMainInvoke": (
        "Files main 19 exact returns, 116 host replies, 68 console events, 38 short budgets, "
        "12 depth limits and 116 invalid writes rejected"
    ),
}


def check(args):
    replay(args, "files", MODULES, "HostFilesRelease", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
