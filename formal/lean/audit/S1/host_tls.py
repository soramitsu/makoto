"""Replay the Windows TLS credential reader and credential-size helper."""

from host_call_audit import COMMON, arguments, replay

MODULES = (
    *COMMON,
    "DataCallExtend", "DataGoalExtend", "DataSpecExtend", "DataSubsetCheck", "DataSubsetProof", "DataSubsetScalar",
    "HostPairEdge", "HostValuePair", "HostValueTree", "HostTreeBound", "HostTimedValues", "HostPairChecks",
    "HostTlsRows", "HostTlsRun", "HostEntryStore", "HostCredentialTyped", "HostCredentialRun",
)
TARGETS = (
    "Sequence.withEdge", "Wrapper.valuePair", "Sequence.paired", "Sequence.treeBound",
    "Sequence.pairBound", "Sequence.valuesAction", "Sequence.timedValuesStep", "Sequence.timedPairStep",
    "Sequence.pairChecks", "IntegerEntry.strengthen", "IntegerEntry.lengths", "TlsRows.ruleValid", "TlsRows.checked",
    "TlsRows.runs", "TlsRows.certified", "Credential.admissible", "Credential.logical",
    "Credential.result", "Credential.capacity", "Credential.certified",
)
PROBES = {
    "HostTlsProbe": (
        "TLS 6 and 5, 1 + 13 checked rows, 5 missing premises, false claim, "
        "wrong buffer, capacity and status edits rejected"
    ),
    "HostCredentialInvoke": (
        "TLS credential, 18 exact returns, 36 short budgets, 18 depth limits, 54 invalid replies, "
        "6 changed declarations and one extra byte rejected"
    ),
}


def check(args):
    replay(args, "tls", MODULES, "HostCredentialRun", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
