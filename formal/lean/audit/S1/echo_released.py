"""Prove the remaining released echo loop, option, and closure statements."""
from collections import Counter
import re
import textwrap

import real_goals as real
import released_claims as released


COUNTS = {
    "main::send_all": 23, "main::serve_connection": 20,
    "main::listen_port": 3, "main::connection_limit": 4, "main::main": 1,
    "main::serve_connection::{closure#0}": 2,
}


def proof(g):
    claim = g['raw']
    names = re.findall(r"\((\w+) : ", claim.splitlines()[0])
    names.extend(re.findall(r"^  \((h\d+) : ", claim, re.MULTILINE))
    head = "intro " + " ".join(names) + "\n"
    if g["item"] == "main::send_all":
        return head + "subst_vars\n(try simp at *) <;> omega"
    if g["item"] in ("main::connection_limit", "main::listen_port") and "#s14." not in g["id"]:
        rewrite = "rw [h11, h5, h2.1]\n" if g["id"].endswith("#s11.bounds.2") else ""
        return head + rewrite + "have length := digitWindow h15 h17 h18 h19 h20 h21 h22\nomega"
    if g["id"].endswith("#s5.overflow.1"):
        return head + "subst_vars\nsimp only [decide_eq_true_eq] at *\nomega"
    if "#s35.precondition.2" in g["id"]:
        return head + "rw [h74]\ndecide"
    if "#s44." in g["id"] or "#s45." in g["id"]:
        return head + """have len := prefixLength x3_buf t10_0 (by omega) h59
rw [h54, len] at h61
rw [h72] at h73
have notFull := of_decide_eq_false h73
subst_vars
omega"""
    return head + "subst_vars\ntry simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *\ntry dsimp only at *\nomega"


def code(goals):
    # The published statements quantify over unused handles.
    text = ["import MakotoPkg.Defs\nimport EchoGuards\n\nnamespace Makoto.S1.EchoReleased\n"
            "set_option autoImplicit false\nset_option linter.unusedVariables false\n"
            "set_option maxHeartbeats 2000000\n"]
    for i, g in enumerate(goals):
        body = textwrap.indent(proof(g), "  ")
        text.append(f"-- {g['id']}\ntheorem claim{i} :\n{g['raw']} := by\n{body}\n")
    return "\n".join(text)+"\nend Makoto.S1.EchoReleased\n"


def check(args):
    data = released.packet(args, "echo")
    prelude = released.package.sources()["Makoto.Prelude"]
    rows = [r for r in released.bind("echo", data, prelude) if r["item"] in COUNTS]
    ids = [r["id"] for r in rows]
    real.require(Counter(r["item"] for r in rows) == COUNTS and
                 all(row["kind"] == "function" for row in rows), "changed echo paths")
    refused = released.controls("echo", data, prelude, ids)
    modules = {"EchoGuards": (real.HERE / "EchoGuards.lean").read_text(encoding="utf-8"),
               "EchoReleased": code(rows)}
    targets = ["prefixLength", "digitWindow"] + [f"claim{i}" for i in range(len(rows))]
    released.replay(args.work.resolve() / "paths", args.checked, modules,
                    ["Makoto.S1.EchoReleased." + t for t in targets], ["EchoReleased"], data[2]["definitions"])
    real.require(data == released.packet(args, "echo"), "echo inputs changed")
    print(f"Proved all {len(rows)} selected echo path questions and refused {refused} changes.")
    return ids
