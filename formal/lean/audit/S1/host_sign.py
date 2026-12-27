"""Check both calls into the Windows sign_prefix wrapper on the released Core."""

from host_call_audit import arguments, replay

MODULES = (
    "HostBorrowFlow", "HostTimeAllowance", "HostIntegerEntry", "HostValueJoin",
    "HostMutableJoin", "HostMutableEnter", "HostLoanReturn", "HostLentLengths", "HostLentState",
    "HostLentAction", "HostLentChecks", "HostSignRules", "HostSignRows", "HostSignRun",
)
TARGETS = (
    "Wrapper.standardCall", "Sequence.mutableEdge", "Sequence.mutableAdmissible", "Sequence.mutableLoans",
    "Sequence.mutableEnter", "Sequence.loanReturn", "Sequence.Lent.preserved", "Sequence.Lent.close",
    "Sequence.Lent.request", "Sequence.Lent.step", "Sequence.mutableChecks", "SignRows.justified",
    "SignRows.replayValid", "SignRows.checked", "SignRows.result", "SignRows.runs", "SignRows.certified",
)
PROBES = {
    "HostSignProbe": (
        "Crypto sign 13 caller and 8 wrapper questions, 21 false claims, 47 dropped premises, "
        "4 Core edits and trailing data rejected"
    ),
    "HostSignInvoke": (
        "Crypto sign, 6 exact returns, 12 restored loans, 2 console events, 12 short budgets, "
        "6 depth limits, 24 invalid replies and 24 changed lengths rejected"
    ),
}


def check(args):
    replay(args, "crypto", MODULES, "HostSignRun", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
