"""Quote ordered raw Ukehi control-flow goals as data for FlowTerms.lean."""

import json
import re


UNARY = {"not", "decide", "bnot", "neg"}
BINARY = {"add", "sub", "mul", "eq", "ne", "le", "lt", "ge", "gt", "and", "or", "imp", "iff"}
CARRIERS = {"Int": ".int", "Bool": ".bool"}


def quote(s):
    if not isinstance(s, str) or any(c != "\n" and not c.isprintable() for c in s):
        raise ValueError("invalid control-flow string")
    return json.dumps(s, ensure_ascii=False)


def items(xs):
    return "[" + ", ".join(xs) + "]"


def term(t, width):
    match t:
        case ["var", i] if type(i) is int and 0 <= i < width:
            return f"(.var {i})"
        case ["int", n] if isinstance(n, str) and re.fullmatch(r"0|[1-9][0-9]*", n):
            return f"(.int {n})"
        case [op, b] if op in ("truth", "bool") and type(b) is bool:
            return f"(.{op} {str(b).lower()})"
        case [op, a] if op in UNARY:
            return f"(.{op} {term(a, width)})"
        case [op, a, b] if op in BINARY:
            return f"(.{op} {term(a, width)} {term(b, width)})"
        case ["ite", c, a, b]:
            return f"(.ite {term(c, width)} {term(a, width)} {term(b, width)})"
        case _:
            raise ValueError(f"unsupported term or unbound occurrence {t!r}")


def goal(g):
    binders = []
    for name, ty in zip(g["binders"], g["carriers"], strict=True):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) or ty not in CARRIERS:
            raise ValueError("unexpected binder spelling or carrier")
        binders.append(f"({quote(name)}, {CARRIERS[ty]})")
    width = len(binders)
    hyps = items(term(h, width) for h in g["hyps"])
    fields = [quote(g["id"]), quote(g["class"]), items(binders), hyps, term(g["claim"], width)]
    return "⟨" + ", ".join(fields) + "⟩"


def inventory(info):
    rows = info["goals"]
    if type(info["rules"]) is not int or info["rules"] != 2:
        raise ValueError("expected rules version 2")
    if len({g["id"] for g in rows}) != len(rows):
        raise ValueError("duplicate obligation identity")
    goals = items(goal(g) for g in rows)
    # Preserve every original delimiter. Inventory.rendered recovers the
    # complete generated statements by concatenating these checked lines.
    statements = items(items(map(quote, g["statement"].splitlines(keepends=True))) for g in rows)
    return f"⟨2, {goals}, {statements}⟩"
