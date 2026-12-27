"""Check all TLS questions and run the four Windows TLS helper proofs."""

import host_tls
from host_call_audit import arguments, replay

MODULES = (
    *host_tls.MODULES,
    "DataExampleGoals", "DataExampleTranscript", "DataScalarExamples",
    "HostSignRules", "HostSignRows", "HostSignWrapper", "HostCryptoCover",
    "HostMutableJoin", "HostMutableEnter", "HostLoanReturn", "HostLentLengths", "HostLentState",
    "HostNestedState", "HostNestedLent", "HostNestedLentOps", "HostNestedLentHost",
    "HostNestedPair", "HostLentReturn", "HostUpgradeJoin", "HostReaderStage",
    "HostReaderStep", "HostReaderEnter", "HostReaderChecks",
    "HostUpgradeRules", "HostUpgradeRows", "HostServeRules", "HostServeRows",
    "HostTlsDecimal", "HostTlsMainRules", "HostTlsMainRows",
    "HostTlsQuestions", "HostTlsExamples", "HostTlsCover", "HostTlsSize",
    "HostTlsCalls", "HostTlsRelease",
)
TARGETS = (
    *host_tls.TARGETS,
    "Sequence.Nested.checkedLent", "Sequence.Nested.lentStep", "Sequence.Nested.lentHost",
    "Sequence.Nested.timedPairStep", "Sequence.Nested.lentReturn", "Sequence.Nested.keptLen",
    "Sequence.Nested.keptCopy", "Sequence.Nested.keptPair",
    "Sequence.credentialEdge", "Sequence.credentialLoans", "Sequence.credentialAdmissible",
    "Sequence.Reader.Open.early", "Sequence.Reader.step", "Sequence.Reader.enter", "Sequence.Reader.checks",
    "UpgradeRows.justified", "UpgradeRows.checked", "ServeRows.justified", "ServeRows.checked",
    "TlsMainRows.justified", "TlsMainRows.checked", "TlsCover.verified", "TlsCover.Cover.independent",
    "TlsExamples.checked", "TlsSize.sameWalk", "TlsSize.runs", "TlsCalls.credential",
    "TlsCalls.caller", "TlsCalls.upgrade", "TlsCalls.serve", "TlsCalls.released",
    "TlsCalls.helpers", "TlsCalls.certified",
)
PROBES = {
    **host_tls.PROBES,
    "HostTlsSizeProbe": "TLS size 13 questions, 13 false claims, 6 body edits, 2 tree controls, 9 steps and 94 fuel",
    "HostUpgradeJoinProbe": "TLS 6 credential calls, 6 typed child frames, 24 edge and loan controls",
    "HostUpgradeProbe": "TLS upgrade 17 questions, 17 false claims, 69 dropped premises, 7 body edits, 4 signature edits",
    "HostServeProbe": "TLS serve 31 questions, 31 false claims, 114 dropped premises, 9 body edits, 3 signature edits",
    "HostTlsMainProbe": (
        "TLS main 37 rows, 37 false claims, 74 tag edits, 193 dropped premises, "
        "12 body edits, 4 missing callees and short depth"
    ),
    "HostTlsExamplesProbe": (
        "TLS 20 example rows, rejected 10 signs, 10 outcomes, 10 types, 8 slice edits, order and 4 inventory edits\n"
        "TLS 5 body signatures, rejected 72 table edits and 21 spec call edits"
    ),
    "HostUpgradeInvoke": (
        "TLS upgrade, 8 exact returns, 18 credential loans, 18 size calls, 26 host replies, "
        "16 short budgets, 12 depth limits and 52 invalid replies rejected"
    ),
    "HostServeInvoke": (
        "TLS serve, 10 exact returns, 24 credential loans, 24 size calls, 91 host replies, "
        "40 projected events, 20 short budgets, 16 depth limits and 182 invalid replies rejected"
    ),
}


def check(args):
    replay(args, "tls", MODULES, "HostTlsRelease", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
