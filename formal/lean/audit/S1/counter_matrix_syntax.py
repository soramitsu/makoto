"""Reader for the typed statement fragment used by the S1 mixed counter packages.

This module never opens an inventory, certificate or row file. The checked
selectors below require their own derivation from original positive premises.
"""
from __future__ import annotations

import re


def require(p, why):
    if not p:
        raise ValueError(why)


PAIR = "MakotoPkg.m_main.T_Pair"
FIELDS = {
    "f_left": (PAIR, "Cell"),
    "f_right": (PAIR, "Cell"),
    "f_flag": ("Cell", "Int"),
    "f_bytes": ("Cell", "List Int"),
}
FUNS = {"Makoto.Seq.len": 1, "Makoto.Seq.get": 2, "Makoto.Seq.update": 3,
        "Makoto.V2.list_slice": 3, "decide": 1}
TOKEN = re.compile(r":=|Makoto\.(?:Seq\.(?:len|get|update)|V2\.list_slice)\b"
                   r"|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[^\s]")
BINDER = re.compile(r"\(([A-Za-z_][A-Za-z_0-9]*) : ((?:List )?(?:Int|MakotoPkg\.m_main\.T_Pair)|Bool)\)")


class Reader:
    """Each argument is atomic, each nested infix is parenthesized."""

    def __init__(self, line):
        self.tokens = TOKEN.findall(line)
        self.pos = 0

    def peek(self):
        return "" if self.pos >= len(self.tokens) else self.tokens[self.pos]

    def take(self, token=None):
        s = self.peek()
        require(s and (token is None or s == token), f"expected {token}, got {s}")
        self.pos += 1
        return s

    def atom(self):
        s = self.take()
        if s == "(":
            if self.peek().isdigit():
                t = ("int", int(self.take()))
                self.take(":")
                self.take("Int")
            else:
                t = self.expression()
            self.take(")")
        elif s == "{":
            r = self.atom()
            self.take("with")
            f = self.take()
            self.take(":=")
            t = ("with", r, f, self.expression())
            self.take("}")
        elif s in FUNS:
            t = (s.split(".")[-1], *(self.atom() for _ in range(FUNS[s])))
        elif s in {"true", "false"}:
            t = ("bool", s == "true")
        else:
            t = ("var", s)
        while self.peek() == ".":
            self.take()
            t = ("field", t, self.take())
        return t

    def expression(self):
        if self.peek() == "∀":
            self.take()
            name = self.take()
            self.take(":")
            self.take("Int")
            self.take(",")
            return "all", name, self.expression()
        t = self.atom()
        if self.peek() in {"+", "-", "=", "≠", "≤", "<", ">", "∧", "∨", "→"}:
            return self.take(), t, self.atom()
        return t

    def read(self, env):
        t = self.expression()
        require(not self.peek(), f"trailing token {self.peek()}")
        require(typeof(t, env) == "Prop", "proposition expected")
        return t


def typeof(t, env):
    op = t[0]
    if op == "int":
        return "Int"
    if op == "bool":
        return "Bool"
    if op == "var":
        require(t[1] in env, f"unbound {t[1]}")
        return env[t[1]]
    if op == "all":
        require(t[1] not in env and re.fullmatch(r"w[0-9]+", t[1]), "index binder")
        require(typeof(t[2], {**env, t[1]: "Int"}) == "Prop", "non-propositional forall")
        return "Prop"
    if op in ("field", "with"):
        require(t[2] in FIELDS, "unknown field")
        typ, val = FIELDS[t[2]]
        require(typeof(t[1], env) == typ, "wrong record")
        if op == "field":
            return val
        require(typeof(t[3], env) == val, "wrong update")
        return typ
    args = [typeof(x, env) for x in t[1:]]
    if op in ("len", "get", "update", "list_slice"):
        require(args[0].startswith("List "), "expected list")
        elem = args[0][5:]
        expected = {"len": [], "get": ["Int"], "update": ["Int", elem],
                    "list_slice": ["Int", "Int"]}[op]
        require(args[1:] == expected, "list operation argument")
        return {"len": "Int", "get": elem}.get(op, args[0])
    if op == "decide":
        require(args == ["Prop"], "decide expects proposition")
        return "Bool"
    if op in ("=", "≠"):
        require(args[0] == args[1] and args[0] != "Prop", "equality type error")
    else:
        typ = "Prop" if op in ("∧", "∨", "→") else "Int"
        require(args == [typ, typ], f"type error for {op}")
    return "Int" if op in ("+", "-") else "Prop"


def parse(statement):
    lines = statement.splitlines()
    require(len(lines) >= 2, "missing claim")
    entries = BINDER.findall(lines[0])
    header = "∀ " + " ".join(f"({name} : {ty})" for name, ty in entries) + ","
    env = dict(entries)
    require(entries and lines[0] == header and len(env) == len(entries), "bad binders")
    require(not set(env).intersection({"true", "false", "decide", "with"}), "reserved binder")
    hyps = []
    for n, line in enumerate(lines[1:-1], 1):
        m = re.fullmatch(r"  \(h([0-9]+) : (.+)\) →", line)
        require(m and m[1] == str(n), "bad premise order")
        hyps.append(Reader(m[2]).read(env))
    return env, hyps, Reader(lines[-1]).read(env)


def conjuncts(t):
    if t[0] == "∧":
        yield from conjuncts(t[1])
        yield from conjuncts(t[2])
    else:
        yield t


def length_proof(hyps, seq, alias):
    """Closed length or substitution along one whole record equality."""
    facts = [f for t in hyps for f in conjuncts(t) if f[0] == "="]
    ref = seq
    if alias:
        fields = []
        while ref[0] == "field":
            fields.append(ref[2])
            ref = ref[1]
        require(ref[0] == "var" and fields, "projected alias expected")
        for _, lhs, rhs in facts:
            if lhs == ref and rhs[0] == "var":
                ref = rhs
                break
        else:
            raise ValueError("unjustified record substitution")
        for f in reversed(fields):
            ref = ("field", ref, f)
    for _, lhs, rhs in facts:
        if lhs == ("len", ref) and rhs[0] == "int":
            return rhs
    raise ValueError("missing literal length")


def prove_bound(hyps, claim, alias):
    op, idx, length = claim
    require(op in ("<", "≤") and idx[0] == "int" and length[0] == "len", "literal comparison")
    n = length_proof(hyps, length[1], alias)
    require(idx[1] + int(op == "<") <= n[1], "bound not established")
    return idx[1], n[1], op == "<"


def slice_claim(hyps, claim):
    if (claim[0] == ">" and claim[1][0] == "len" and claim[1][1][0] == "list_slice"
            and claim[2] == ("int", 0)):
        _, seq, lo, hi = claim[1][1]
        n = length_proof(hyps, seq, False)
        return ("∧", ("≤", ("int", 0), lo), ("∧", ("<", lo, hi), ("≤", hi, n)))
    return claim
