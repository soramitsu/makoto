"""Check the Windows TLS entry and its two nested call paths."""

import host_tls_calls
from host_call_audit import arguments, replay

MODULES = (
    "HostValueChecks", "HostValueTiming", "HostTimedValue", "HostValueAction", "HostScalarEdge",
    "HostNullaryReturn", "HostNullaryStep", "HostNullaryEdge", "HostNestedValue", "HostNestedConsole",
    "HostNestedLocal", "HostNestedPlan", "HostNestedControl", "HostNestedDispatch", "HostNestedBody",
    "HostTlsJoin", "HostViewLocal", "HostSharedPlan", "HostSharedControl", "HostSharedDispatch",
    "HostSharedBody", "HostSharedInvoke", "HostSharedRoot", "HostTlsWhole",
)
TARGETS = (
    "Sequence.tlsEdge", "Sequence.upgradeLoans", "Sequence.serveLoans", "Sequence.upgradeAdmissible",
    "Sequence.serveAdmissible", "Wrapper.upgradeCall", "Sequence.Nested.branchLent",
    "Sequence.Nested.consoleLent", "Sequence.Shared.host", "Sequence.Shared.branch",
    "Sequence.Shared.pop", "Sequence.Shared.deliver", "Sequence.Shared.dispatch",
    "Sequence.Shared.edge", "Sequence.Shared.build", "Sequence.Shared.invoke",
    "Sequence.Shared.upgrade", "Sequence.Shared.serve", "Sequence.Shared.combine",
    "Sequence.Shared.rootChecks", "TlsWhole.checks", "TlsWhole.entry", "TlsWhole.valid", "TlsWhole.certified",
)
PROBES = {
    "HostTlsMainInvoke": (
        "TLS main, 5 exact returns, 48 host replies, 14 projected events, "
        "10 short budgets, 8 depth limits and 96 invalid replies rejected"
    ),
}


def check(args):
    replay(args, "tls", MODULES, "HostTlsWhole", TARGETS, PROBES, checked=host_tls_calls.MODULES)


if __name__ == "__main__":
    check(arguments(__doc__, parent="host_tls_calls.py"))
