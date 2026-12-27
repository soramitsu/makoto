"""Check all four Windows Crypto bodies, six examples and three refinements."""

import host_sign
from host_call_audit import arguments, replay

MODULES = (
    *host_sign.MODULES,
    "HostLeafBound", "HostTimedChild", "HostTimedEdges", "HostScalarEdge",
    "HostValueTiming", "HostValueAction", "HostTimedValue", "HostValueChecks",
    "HostNullaryEdge", "HostNullaryStep", "HostNullaryReturn", "HostNestedState", "HostNestedLocal",
    "HostNestedValue", "HostNestedPlan", "HostNestedControl", "HostNestedConsole", "HostNestedDispatch",
    "DataExampleGoals", "DataExampleTranscript", "DataScalarExamples", "DataSpecQuestions",
    "HostNestedLoan", "HostNestedBody", "HostNestedApply", "HostNestedBorrow", "HostSignWrapper",
    "HostVectorRows", "HostCryptoCover", "HostCryptoQuestions", "HostCryptoExamples",
    "HostCryptoSpecs", "HostVectorRun", "HostCryptoRun",
)
TARGETS = (
    *host_sign.TARGETS,
    "Sequence.Nested.loanEdge", "Sequence.Nested.build", "Sequence.Nested.invoke",
    "Sequence.Nested.ordinary", "Sequence.Nested.rootChecks", "Sequence.Nested.borrowed",
    "SignRows.independent", "SignRows.requires", "SignRows.post", "SignRows.uniformWrapper",
    "VectorRows.checked", "VectorRows.Bundle.entryShape", "VectorRows.Caller.initial",
    "CryptoCover.verified", "CryptoCover.certified", "CryptoCover.Uniform.whole",
    "CryptoExamples.checked", "CryptoSpecs.checked", "CryptoSpecs.Projection.range",
    "CryptoRun.signChild", "CryptoRun.vectorsChild", "CryptoRun.fromChild",
    "CryptoRun.valid", "CryptoRun.certified",
)
PROBES = {
    **host_sign.PROBES,
    "HostCryptoCoverProbe": "Crypto body table checked, 41 table edits and 21 spec call edits rejected",
    "HostCryptoExamplesProbe": (
        "Crypto 26 body and 14 declaration questions, 6 polarities, 8 outcomes, 8 slice edits, order and count"
    ),
    "HostCryptoSpecsProbe": (
        "Crypto specification projections, 3 refinement questions, 12 parameter facts, "
        "18 changed declarations, 18 changed questions, 3 changed tables and trailing byte rejected"
    ),
    "HostVectorProbe": (
        "Crypto vectors 5 questions, main 0 in both walks, 5 false claims, 8 dropped premises, 8 Core edits"
    ),
    "HostVectorInvoke": (
        "Crypto vectors and main, 8 exact returns, 22 host replies, 12 projected byte events, "
        "16 short budgets, 12 depth limits and 44 invalid replies rejected"
    ),
}


def check(args):
    replay(args, "crypto", MODULES, "HostCryptoRun", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
