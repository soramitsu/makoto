"""Independent DAG lowering and case propagation. No row or witness input."""
from __future__ import annotations

import math
from collections import deque

from counter_matrix_syntax import PAIR, parse, prove_bound, require, slice_claim


class Outside(Exception):
    """A well-typed term outside the arithmetic abstraction."""


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def negate(row):
    return (-row[0] - 1, *(-x for x in row[1:]))


class Graph:
    def __init__(self, env):
        self.env = env
        self.cols = {}
        self.nodes = []
        self.index = {}
        self.parents = []
        self.lengths = []
        self.premises = []
        self.dropped = []
        self.nfork = 0
        self.cycles = []

    def intern(self, op, *args):
        if op == "not":
            inner = self.nodes[args[0]]
            if inner[0] == "not":
                return inner[1]
            if inner[0] == "const":
                return self.intern("const", not inner[1])
        if op in ("and", "or", "iff"):
            a, b = args
            if a == b:
                return self.intern("const", True) if op == "iff" else a
            if self.nodes[a] == ("not", b) or self.nodes[b] == ("not", a):
                return self.intern("const", op == "or")
            for i, j in ((a, b), (b, a)):
                if self.nodes[i][0] == "const":
                    val = self.nodes[i][1]
                    if op == "iff":
                        return j if val else self.intern("not", j)
                    return i if val == (op == "or") else j
        key = (op, *args)
        if key not in self.index:
            n = self.index[key] = len(self.nodes)
            if op not in ("const", "atom"):
                for i in args:
                    self.parents[i].append(n)
            self.nodes.append(key)
            self.parents.append([])
        return self.index[key]

    def nonnegative(self, row):
        divisor = math.gcd(*row[1:])
        if not divisor:
            return self.intern("const", row[0] >= 0)
        return self.intern("atom", tuple(x // divisor for x in row))

    def term(self, t, premise=False):
        op = t[0]
        if op == "var":
            x = t[1]
            ty = self.env[x]
            if ty == PAIR:
                raise Outside
            if x not in self.cols:
                col = list(self.env).index(x) + 1
                row = tuple(int(i == col) for i in range(len(self.env) + 1))
                if ty.startswith("List "):
                    self.lengths.append(self.nonnegative(row))
                self.cols[x] = (ty, self.nonnegative(row) if ty == "Bool" else row)
            return self.cols[x]
        if op == "int":
            return "Int", (t[1],) + (0,) * len(self.env)
        if op == "bool":
            return "Bool", self.intern("const", t[1])
        if op == "decide":
            return "Bool", self.term(t[1])[1]
        if op == "len":
            return "Int", self.term(t[1])[1]
        if op == "update":
            return self.term(t[1])
        if op in ("field", "with", "list_slice", "all", "get"):
            raise Outside
        ty, a = self.term(t[1])
        _, b = self.term(t[2])
        if ty.startswith("List ") and not (op == "=" and premise):
            raise Outside
        if op == "+":
            return "Int", tuple(x + y for x, y in zip(a, b, strict=True))
        if op == "-":
            return "Int", subtract(a, b)
        if op in ("∧", "∨", "→"):
            if op == "→":
                a = self.intern("not", a)
            k = self.intern("and" if op == "∧" else "or", a, b)
        elif op in ("=", "≠"):
            if ty == "Bool":
                k = self.intern("iff", a, b)
            else:
                k = self.intern("and", self.nonnegative(subtract(a, b)),
                                self.nonnegative(subtract(b, a)))
        else:
            require(op in ("<", "≤", ">"), "unsupported ordering")
            k = self.nonnegative(subtract(a, b) if op == "<" else subtract(b, a))
        return "Prop", self.intern("not", k) if op in ("<", ">", "≠") else k

    def lower(self, hyps, claim):
        try:
            self.claim = self.term(claim)[1]
        except Outside as e:
            raise ValueError("claim outside direct fragment") from e
        for i, h in enumerate(hyps, 1):
            try:
                self.premises.append(self.term(h, True)[1])
            except Outside:
                # Omitting a premise weakens the arithmetic counterexample.
                # Keep columns and length facts collected in the visited prefix.
                self.dropped.append(i)
        order = [0] + [i for i, x in enumerate(self.env, 1) if x in self.cols]
        self.nodes = [(op, tuple(xs[0][j] for j in order)) if op == "atom" else (op, *xs)
                      for op, *xs in self.nodes]
        self.roots = [(i, node[1]) for i, node in enumerate(self.nodes) if node[0] == "const"]
        self.roots.extend((i, True) for i in [*reversed(self.premises), *self.lengths])
        self.roots.append((self.claim, False))


def cycle(rows):
    """Stop at a negative difference cycle. Never discard its obligations."""
    arcs = []
    for r in rows:
        pos = [i for i, x in enumerate(r[1:], 1) if x > 0]
        neg = [i for i, x in enumerate(r[1:], 1) if x < 0]
        if len(pos) <= 1 and len(neg) <= 1 and all(abs(x) <= 1 for x in r[1:]):
            arcs.append(((pos or [0])[0], (neg or [0])[0], r[0]))
    d = [0] * (len(rows[0]) if rows else 1)
    for _ in d:
        changed = False
        for a, b, c in arcs:
            if d[a] + c < d[b]:
                d[b] = d[a] + c
                changed = True
        if not changed:
            return False
    return True


class Conflict(Exception):
    pass


class Branch:
    def __init__(self, graph, parent=None):
        self.graph = graph
        self.pending = []
        self.known = dict(parent.known) if parent else {}
        self.choices = deque(parent.choices) if parent else deque()
        self.bounds = dict(parent.bounds) if parent else {}
        self.atoms = list(parent.atoms) if parent else []

    def assign(self, i, v):
        if self.known.get(i) == v:
            return
        if i in self.known:
            raise Conflict(i)
        self.known[i] = v
        self.pending.append(i)

    def propagate(self, i):
        op, *children = self.graph.nodes[i]
        if op in ("atom", "const"):
            return
        p = self.known.get(i)
        a = children[0]
        x = self.known.get(a)
        if op == "not":
            if p is not None:
                self.assign(a, not p)
            elif x is not None:
                self.assign(i, not x)
            return
        b = children[1]
        y = self.known.get(b)
        if op == "iff":
            if x is not None and y is not None:
                self.assign(i, x == y)
            elif p is not None:
                if x is not None:
                    self.assign(b, p == x)
                elif y is not None:
                    self.assign(a, p == y)
                else:
                    self.choices.append(i)
            return
        decided = op == "or"
        if decided in (x, y):
            self.assign(i, decided)
        elif None not in (x, y):
            self.assign(i, not decided)
        elif p is not None:
            if p != decided:
                self.assign(a, p)
                self.assign(b, p)
            elif x is not None:
                self.assign(b, p)
            elif y is not None:
                self.assign(a, p)
            else:
                self.choices.append(i)

    def rows(self):
        for i, sign in self.atoms:
            row = self.graph.nodes[i][1]
            yield row if sign else negate(row)

    def explore(self, branches, start):
        try:
            for i, v in start:
                self.assign(i, v)
            while self.pending:
                i = self.pending.pop()
                op, x, *_ = self.graph.nodes[i]
                if op == "atom":
                    self.atoms.append((i, self.known[i]))
                    c, *coeff = x if self.known[i] else negate(x)
                    opp = tuple(-a for a in coeff)
                    if opp in self.bounds and c + self.bounds[opp] < 0:
                        break
                    key = tuple(coeff)
                    self.bounds[key] = min(self.bounds.get(key, c), c)
                self.propagate(i)
                for j in self.graph.parents[i]:
                    self.propagate(j)
            else:
                while self.choices:
                    op, a, b = self.graph.nodes[self.choices.popleft()]
                    if a in self.known or b in self.known:
                        continue
                    self.graph.nfork += 1
                    if cycle(list(self.rows())):
                        self.graph.cycles.append(self.graph.nfork)
                        break
                    for sign in (op != "and", op == "and"):
                        Branch(self.graph, self).explore(branches, [(a, sign)])
                    return
        except Conflict:
            return
        branches.append(list(self.rows()))


def lower(statement, cls, selector):
    require(cls in {"bounds", "disjoint", "invariant_entry", "invariant_preserved",
                    "overflow", "postcondition", "precondition", "termination"}, "class")
    env, hyps, claim = parse(statement)
    if selector in ("bounds", "congruence"):
        require(cls == "bounds", "bound selector on non-bound")
        proof = prove_bound(hyps, claim, selector == "congruence")
        return 0, [[["-1"]]], proof
    require(selector == "direct", "selector")
    g = Graph(env)
    g.lower(hyps, slice_claim(hyps, claim))
    branches = []
    Branch(g).explore(branches, g.roots)
    width = len(g.cols)
    if not branches:
        branches.append([(-1,) + (0,) * width])
    nodes = [[op, list(map(str, args[0]))] if op == "atom" else [op, *args]
             for op, *args in g.nodes]
    problem = [nodes, [*reversed(g.premises), *g.lengths], g.claim, g.cycles]
    return width, [[[str(x) for x in row] for row in br] for br in branches], problem


def derive(statement: str, cls: str, selector: str) -> tuple[int, list[list[list[str]]]]:
    width, rows, _ = lower(statement, cls, selector)
    return width, rows


if __name__ == "__main__":
    from counter_matrix_check import main
    main()
