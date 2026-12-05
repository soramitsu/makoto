"""Small expression DAG for the SHA compression cutpoints and their Lean goals."""

from dataclasses import dataclass
from hashlib import sha256
from macho import require


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple


def variable(name):
    return Expr("var", (name,))


def op(k, a, b=None):
    if k in ("shl", "shr") and b == 0:
        return a
    if k in ("xor", "or", "add") and a == 0:
        return b
    if k in ("xor", "or", "add") and b == 0:
        return a
    if k in ("shl", "shr") and a == 0:
        return 0
    if k == "not":
        return Expr(k, (a,))
    return Expr(k, (a, b))


def rotate(a, n, bits):
    require(0 < n < bits, "invalid rotate")
    return op("or", op("shr", a, n), op("shl", a, bits - n))


class Equations:
    def __init__(self, bits):
        self.bits = bits
        self.forms = {}

    def prove(self, a, b):
        if a == b:
            return

        def terms(x):
            if not isinstance(x, Expr):
                return {x}
            if x.op in ("var", "byte"):
                return {x}
            return {x}.union(*(terms(y) for y in (x.args[:1] if x.op in ("shl", "shr") else x.args)))

        common = terms(a) & terms(b)
        vs = {}

        def emit(x):
            if (
                (x in common and (not isinstance(x, Expr) or x.op not in ("not", "and")))
                or isinstance(x, Expr)
                and x.op in ("var", "byte")
            ):
                if x not in vs:
                    vs[x] = len(vs)
                return "v" + str(vs[x])
            if isinstance(x, int):
                return f"({x} : BitVec {self.bits})"
            u = emit(x.args[0])
            if x.op == "not":
                return f"(~~~{u})"
            if x.op in ("shl", "shr"):
                return "(" + u + (" <<< " if x.op == "shl" else " >>> ") + str(x.args[1]) + ")"
            sym = {"and": "&&&", "or": "|||", "xor": "^^^", "add": "+"}[x.op]
            return "(" + u + " " + sym + " " + emit(x.args[1]) + ")"

        l, r = emit(a), emit(b)
        form = (l, r, len(vs))
        if form not in self.forms:
            self.check_counterexample(a, b)
            self.forms[form] = len(self.forms)

    def check_counterexample(self, a, b):
        """Reject mismatches before elaborating the full universal equality."""
        mask = (1 << self.bits) - 1

        def evaluate(expr):
            if isinstance(expr, int):
                return expr & mask
            if expr.op in ("var", "byte"):
                key = repr(expr.args).encode()
                return int.from_bytes(sha256(key).digest()[:8], "little") & mask
            left = evaluate(expr.args[0])
            if expr.op == "not":
                return (~left) & mask
            right = evaluate(expr.args[1])
            if expr.op == "shl":
                return (left << right) & mask
            if expr.op == "shr":
                return left >> right
            if expr.op == "add":
                return (left + right) & mask
            if expr.op == "xor":
                return left ^ right
            if expr.op == "and":
                return left & right
            if expr.op == "or":
                return left | right
            raise ValueError("unknown SHA cutpoint operation")

        require(evaluate(a) == evaluate(b), "counterexample to SHA compression cutpoint equality")

    def module(self):
        res = []
        for (l, r, count), n in self.forms.items():
            vs = " ".join("v" + str(i) for i in range(count))
            bind = f"({vs} : BitVec {self.bits})" if vs else ""
            res.append(
                f"theorem step{self.bits}_{n} {bind} : {l} = {r} := by\n"
                "  first | rfl | ac_rfl | (simp only [shaChoice, shaMajor, shaMajorR]; ac_rfl)\n"
            )
        return res
