"""Quote typed rules-2 projections from the ordered raw Ukehi inventory."""

import re

from flow_terms import items, quote


VARIABLES = {"int": "iv", "bytes": "bv", "pair": "pv", "flag": "fv", "opt": "ov"}
EQUALITIES = {"int": "eq", "bytes": "bytesEq", "pair": "pairEq", "flag": "flagEq", "opt": "optEq"}
COMPARISONS = {"lt": "flagLt", "gt": "flagGt", "le": "flagLe", "ge": "flagGe",
               "eq": "flagIntEq", "ne": "flagIntNe"}
APPLICATIONS = {
    "some": ("present", "opt", ("int",)),
    "Option.isSome": ("isSome", "flag", ("opt",)),
    "Makoto.Seq.len": ("len", "int", ("bytes",)),
    "Makoto.Seq.get": ("get", "int", ("bytes", "int")),
    "Makoto.Seq.update": ("update", "bytes", ("bytes", "int", "int")),
    "Makoto.V2.list_set": ("listSet", "bytes", ("bytes", "int", "int")),
    "Makoto.V2.list_slice": ("slice", "bytes", ("bytes", "int", "int")),
    "Makoto.V2.list_splice": ("splice", "bytes", ("bytes", "int", "int", "bytes")),
}


def carrier(c):
    match c:
        case "Int":
            return "int"
        case "Bool":
            return "flag"
        case ["list", "Int"]:
            return "bytes"
        case ["option", "Int"]:
            return "opt"
        case ["named", "main", "Pair"]:
            return "pair"
        case _:
            raise ValueError(f"unsupported projection carrier {c!r}")


def right(field):
    match field:
        case "f_left":
            return "false"
        case "f_right":
            return "true"
        case _:
            raise ValueError(f"unknown Pair field {field!r}")


def term(t, kinds, inner=False, *, signed=False):
    def operand(raw, expected):
        kind, value = term(raw, kinds, inner, signed=signed)
        if kind != expected:
            raise ValueError(f"expected {expected}, got {kind} in {raw!r}")
        return value

    match t:
        case ["var", i] if type(i) is int and 0 <= i < len(kinds):
            kind = kinds[i]
            return kind, f"(.{VARIABLES[kind]} {i})"
        case ["var", i] if type(i) is int and inner and i == len(kinds):
            return "int", ".bound"
        case ["bool", b] if type(b) is bool:
            return "flag", f"(.flag {str(b).lower()})"
        case ["bnot", a]:
            return "flag", f"(.bnot {operand(a, 'flag')})"
        case ["not", a]:
            return "prop", f"(.pnot {operand(a, 'prop')})"
        case ["app", name, [a, b]] if signed and name in ("Int.tdiv", "Int.tmod"):
            return "int", f"(.{name[4:]} {operand(a, 'int')} {operand(b, 'int')})"
        case ["decide", [str(op), a, b]] if op in COMPARISONS:
            return "flag", f"(.{COMPARISONS[op]} {operand(a, 'int')} {operand(b, 'int')})"
        case ["int", n] if isinstance(n, str) and re.fullmatch(r"0|[1-9][0-9]*", n):
            return "int", f"(.num {n})"
        case ["int", n] if signed and isinstance(n, str) and re.fullmatch(r"-[1-9][0-9]*", n):
            return "int", f"(.negSucc ({n[1:]} - 1))"
        case ["proj", a, field]:
            return "int", f"(.field {operand(a, 'pair')} {right(field)})"
        case ["update", a, field, v]:
            return "pair", f"(.put {operand(a, 'pair')} {right(field)} {operand(v, 'int')})"
        case ["app", str(name), list(args)] if name in APPLICATIONS:
            op, result, inputs = APPLICATIONS[name]
            values = (operand(x, k) for x, k in zip(args, inputs, strict=True))
            return result, f"(.{op} {' '.join(values)})"
        case ["optionMatch", a, "b0_b", ["eq", ["var", i], b], ["truth", True]] if (
                not inner and type(i) is int and i == len(kinds)):
            return "prop", f"(.payload {operand(a, 'opt')} {operand(b, 'int')})"
        case ["forall", "w0", "Int", body] if not inner:
            kind, value = term(body, kinds, True, signed=signed)
            if kind != "prop":
                raise ValueError("non-propositional body of the element bound")
            return "prop", f"(.every {value})"
        case ["eq", a, b]:
            kind, left = term(a, kinds, inner, signed=signed)
            if kind not in EQUALITIES:
                raise ValueError("unsupported projection equality")
            return "prop", f"(.{EQUALITIES[kind]} {left} {operand(b, kind)})"
        case [op, a, b] if op in ("lt", "le", "gt", "ne", "sub", "add", "mul"):
            result = "int" if op in ("add", "sub", "mul") else "prop"
            return result, f"(.{op} {operand(a, 'int')} {operand(b, 'int')})"
        case [op, a, b] if op in ("and", "or", "imp"):
            return "prop", f"(.{op} {operand(a, 'prop')} {operand(b, 'prop')})"
        case _:
            raise ValueError(f"unknown projection term or unbound occurrence {t!r}")


def row_parts(g, *, share=None, signed=False):
    names = g["binders"]
    kinds = list(map(carrier, g["carriers"]))
    if (any(not isinstance(n, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", n) for n in names)
            or len(names) != len(set(names)) or {"w0", "b0_b"}.intersection(names)):
        raise ValueError("invalid or shadowed projection binder")
    binders = items(f"({quote(n)}, .{k})" for n, k in zip(names, kinds, strict=True))

    def prop(raw):
        kind, text = term(raw, kinds, signed=signed)
        if kind != "prop":
            raise ValueError("non-proposition in a rules-2 obligation")
        return text

    hyps = list(map(prop, g["hyps"]))
    if share is not None:
        binders = share("List Decl", binders)
        hyps = [share("E .prop", t) for t in hyps]
    return quote(g["id"]), quote(g["class"]), binders, items(hyps), prop(g["claim"])


def row(g, *, share=None, signed=False):
    return "⟨" + ", ".join(row_parts(g, share=share, signed=signed)) + "⟩"


def inventory(info, *, signed=False):
    if type(info["rules"]) is not int or info["rules"] != 2:
        raise ValueError("expected rules version 2")
    rows = info["goals"]
    if len({g["id"] for g in rows}) != len(rows):
        raise ValueError("duplicate projection obligation identity")
    statements = items(items(map(quote, g["statement"].splitlines(keepends=True))) for g in rows)
    terms = items(row(g, signed=signed) for g in rows)
    return f"⟨2, {terms}, {statements}⟩"
