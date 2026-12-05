"""Typed SSA expressions for kernel-checked bit-vector equivalence goals."""

from dataclasses import dataclass


class Unsupported(ValueError):
    """The input requires semantics beyond the checked fragment."""


@dataclass(frozen=True)
class Term:
    name: str
    width: int  # zero means Lean Bool
    literal: int | None = None


class Terms:
    def __init__(self):
        self.vars = {}
        self.memory = False
        self.extra_memories = set()
        self.sums = {}
        self.lines = []
        self.cache = {}

    def var(self, name, width):
        if name in self.vars and self.vars[name] != width:
            raise Unsupported("symbolic variable width changed")
        self.vars[name] = width
        return Term(name, width)

    def bind(self, expr, width):
        key = expr, width
        if key not in self.cache:
            value = Term(f"v{len(self.lines)}", width)
            self.cache[key] = value
            self.lines.append((value, expr))
        return self.cache[key]

    def resize(self, val, width):
        if val.width == width:
            return val
        if val.literal is not None:
            return num(val.literal, width)
        return self.bind(f"BitVec.setWidth {width} {val.name}", width)

    def extend(self, val, width, signed=False):
        if not signed or width <= val.width:
            return self.resize(val, width)
        if val.literal is not None:
            raw = val.literal
            return num(raw - (1 << val.width) if raw >> (val.width - 1) else raw, width)
        return self.bind(f"BitVec.signExtend {width} {val.name}", width)

    def op(self, a, operator, b):
        assert a.width == b.width
        if a.literal is not None and b.literal is not None:
            x, y = a.literal, b.literal
            relations = {"==": x == y, "!=": x != y, "<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y}
            if operator in relations:
                return boolean(relations[operator])
            if a.width:
                if operator == "<<<":
                    return num(0 if y >= a.width else x << y, a.width)
                if operator == ">>>":
                    return num(0 if y >= a.width else x >> y, a.width)
                value = {"+": x + y, "-": x - y, "*": x * y, "&&&": x & y, "|||": x | y, "^^^": x ^ y}.get(
                    operator
                )
                if value is not None:
                    return num(value, a.width)
        if a.width and a.literal == 0 and operator in ("+", "^^^", "|||"):
            return b
        if a.width and b.literal == 0 and operator in ("+", "-", "^^^", "|||", "<<<", ">>>"):
            return a
        if operator in ("&&", "||"):
            if a == b:
                return a
            if a.literal is not None:
                return (b if a.literal else a) if operator == "&&" else (a if a.literal else b)
            if b.literal is not None:
                return self.op(b, operator, a)
        if operator == "==" and a == b:
            return boolean(True)
        width = 0 if operator in ("==", "!=", "<", "<=", ">", ">=") else a.width
        if operator in ("<", "<=", ">", ">="):
            return self.bind(f"decide ({a.name} {operator} {b.name})", 0)
        value = self.bind(f"{a.name} {operator} {b.name}", width)
        if operator in ("+", "-"):
            self.sums[value] = (a, operator, b)
        return value

    def address(self, index):
        # Both languages address bytes modulo 2^64. Collect the exact affine
        # form to identify congruent reads by offset in a common memory.
        atoms = {}
        const = 0

        def collect(node, sign):
            nonlocal const
            if node.literal is not None:
                const += sign * node.literal
            elif node in self.sums:
                a, op, b = self.sums[node]
                collect(a, sign)
                collect(b, sign if op == "+" else -sign)
            else:
                atoms[node] = atoms.get(node, 0) + sign

        collect(index, 1)
        acc = num(const, 64)
        for atom, coefficient in sorted(atoms.items(), key=lambda p: p[0].name):
            if coefficient:
                term = atom if coefficient == 1 else self.op(atom, "*", num(coefficient, 64))
                acc = term if acc.literal == 0 else self.op(acc, "+", term)
        return acc

    def no(self, a):
        return boolean(not a.literal) if a.literal is not None else self.bind(f"!{a.name}", 0)

    def both(self, a, b):
        return self.op(a, "&&", b)

    def either(self, a, b):
        return self.op(a, "||", b)

    def select(self, condition, yes, no):
        assert yes.width == no.width
        if condition.literal is not None:
            return yes if condition.literal else no
        if yes == no:
            return yes
        return self.bind(f"if {condition.name} then {yes.name} else {no.name}", yes.width)

    def to_bit(self, guard):
        return self.select(guard, num(1, 1), num(0, 1))

    def truth(self, bit):
        return self.op(bit, "!=", num(0, bit.width))

    def outcomes(self, paths, width):
        valid, value = boolean(False), num(0, width)
        for guard, result in paths:
            valid = self.either(valid, guard)
            value = self.select(guard, result, value)
        return valid, value

    def binders(self):
        args = " ".join(f"({n} : BitVec {w})" for n, w in self.vars.items())
        if self.memory:
            args += " (initialBytes : BitVec 64 → BitVec 8)"
        args += "".join(f" ({n} : BitVec 64 → BitVec 8)" for n in sorted(self.extra_memories))
        return args

    def proposition(self, claim):
        bindings = (f"let {v.name} : {typename(v.width)} := {expr}" for v, expr in self.lines)
        return "\n  ".join([*bindings, f"{claim.name} = true"])

    def theorem(self, name, claim, tactic):
        return f"theorem {name} {self.binders()} :\n  {self.proposition(claim)} := by\n  {tactic}\n"


def typename(width):
    return f"BitVec {width}" if width else "Bool"


def num(n, width):
    n = n % (1 << width)
    return Term(f"({n} : BitVec {width})", width, n)


def boolean(b):
    return Term("true" if b else "false", 0, int(bool(b)))
