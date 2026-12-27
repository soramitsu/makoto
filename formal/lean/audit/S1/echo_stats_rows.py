"""Replay the ordered Echo counter, constructor and closure questions."""

from host_call_audit import arguments, replay

MODULES = ("EchoStatsRules", "EchoStatsCalls", "EchoStatsRows")
TARGETS = ("EchoStats.replayValid", "EchoStats.verified", "EchoStats.checked")
PROBES = {
    "EchoStatsProbe": "Echo Stats 23 questions, 20 false claims, 20 missing binders, 196 dropped premises, 19 edits",
}


def check(args):
    replay(args, "echo", MODULES, "EchoStatsRows", TARGETS, PROBES)


if __name__ == "__main__":
    check(arguments(__doc__))
