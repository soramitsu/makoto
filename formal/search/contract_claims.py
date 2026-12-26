"""Random near-true contracts: calls, loans, recursion, refinements, invariants, quantifiers.

Every unit `fN` consists of the entry function `fN(a, b, p)` and its helpers `fN_*`. The
claims carry a small random error in about two of five cases, so that a proof rule which
ignores a boundary proves something false.
"""
import random

import arithmetic_claims as arith

lim, table, BITS = arith.lim, arith.table, arith.BITS


class Unit:
    def __init__(self, r, name):
        self.r, self.name = r, name
        self.t = r.choice(["u8", "u16", "u32", "u64", "u64", "i32", "i64", "i8"])
        self.arr = True
        self.f = arith.F(r, name)
        self.f.t, self.f.vars, self.f.arr = self.t, {"a": self.t, "b": self.t}, True

    def c(self, *xs):
        return self.r.choice(xs)

    def d(self):
        """The claimed error."""
        x = self.c(0, 0, 0, 0, 0, 0, 1, -1, self.r.randrange(-2, 6), 2)
        return f" + {x}" if x > 0 else f" - {-x}" if x < 0 else ""

    def cond(self, *names):
        x = self.c(*names)
        return f"{x} {self.c('<', '<=', '==', '!=', '>', '>=')} {self.c(*names, str(self.f.k(self.t)))}"

    def result(self):
        """An expression over a and b, with claims about it that are true or almost true."""
        t, n, d = self.t, BITS[self.t], self.d()
        lo, hi = lim(t)
        m = 2 ** self.r.randrange(1, n - 1) - 1
        k = max(1, self.f.k(t))
        rows = [
            (f"a & {m}", [f"R <= {m}{d}", f"R >= 0{d}", f"R == a % {m + 1}{d}", f"R <= a{d}" if lo == 0 else f"R < {m + 1}{d}"]),
            (f"if a < b {{ a }} else {{ b }}", [f"R <= a{d}", f"R <= b{d}", "R == a || R == b", f"a < b ==> R {self.c('==', '<')} a", "R < a || R < b"]),
            (f"if a < b {{ b }} else {{ a }}", [f"R >= a{d}", f"R >= b{d}", "R > a ==> R == b", "R == a ==> b < a"]),
            (f"a % {k}", [f"R < {k}{d}", f"R > -{k}{d}", f"a >= 0 ==> R == a % {k}{d}", f"R <= {k - 1}{d}"]),
            (f"a / {k}", [f"a >= 0 ==> R * {k} <= a{d}", f"R <= a{d}", f"a >= 0 ==> a < R * {k} + {k}{d}"]),
            ("a ^ b", [f"R ^ b == a{d}", "a == b ==> R == 0", "R == 0 ==> a == b", "R != 0 || a <= b"]),
            (f"a -% b", [f"a >= b ==> R == a - b{d}", f"R == (a - b) % {2 ** n}{d}", "R == 0 ==> a == b"]),
            (f"if {self.cond('a', 'b')} {{ {self.f.k(t)} }} else {{ b }}", [f"R == b || R == {self.f.k(t)}", f"R {self.c('<=', '>=')} b{d}"]),
        ]
        return self.c(*rows)

    # The unit shapes ------------------------------------------------------------------------

    def call(self):
        e, claims = self.result()
        ens = self.r.sample(claims, self.r.randrange(1, min(3, len(claims)) + 1))
        req = self.cond("a", "b") if self.r.random() < .4 else None
        head = f"fn {self.name}_h(a: {self.t}, b: {self.t}) -> {self.t}\n" + (f"    requires {req}\n" if req else "") + "".join(f"    ensures {x.replace('R', 'result')}\n" for x in ens) + f"{{ {e} }}\n"
        guard = f"if !({self.c(req, req, self.cond('a', 'b'))}) {{ return; }}\n    " if req else ""
        swap = self.c(("a", "b"), ("a", "b"), ("b", "a"), ("a", "a"))
        after = self.c(*claims).replace("R", "r")
        return head, f"{guard}let r: {self.t} = {self.name}_h({swap[0]}, {swap[1]});\n    assert {after};"

    def lend(self):
        op = self.c("^", "&", "|", "+%", "-%")
        n = self.r.randrange(2, 5)
        i, j = self.r.randrange(n), self.r.randrange(n)
        post = self.c(f"x == old(x) {op} y", f"x == y {op} old(x)", f"x {self.c('<=', '>=')} old(x){self.d()}")
        head = f"fn {self.name}_m(x: &mut {self.t}, y: {self.t})\n    ensures {post}\n{{ x = x {op} y; }}\n"
        at = self.c(str(i), "p")
        use = f"let mut z: [{self.t}; {n}] = [{self.c('a', 'b')}; {n}];\n    if p >= {n} {{ return; }}\n    z[{j}] = {self.c('a', 'b')};\n    {self.name}_m(&mut z[{at}], {self.c('a', 'b')});\n    "
        claim = self.c(f"z[{j}] == a", f"z[{j}] == b", f"p != {j} ==> z[{j}] == {self.c('a', 'b')}", f"z[{at}] == a {op} b", f"forall |q in 0..{n}| q != p ==> z[q] == a", f"z[{j}] {self.c('<=', '>=')} z[{i}]")
        return head, use + f"assert {claim};"

    def recursion(self):
        k, m = self.r.randrange(1, 5), self.r.randrange(1, 9)
        post = self.c(f"result == s + n * {k}{self.d()}", f"result >= s{self.d()}", f"result <= s + n * {k}{self.d()}", f"n > 0 ==> result > s{self.d()}", f"result % {k} == s % {k}")
        head = f"fn {self.name}_r(n: u32, s: u32) -> u32\n    requires n <= 60 && s <= 1000\n    ensures {post}\n    decreases n\n{{ if n == 0 {{ s }} else {{ {self.name}_r(n - 1, s{self.c('', '')}) + {k} }} }}\n"
        return head, f"let r: u32 = {self.name}_r({m}, 7);\n    assert {self.c(f'r == {7 + k * m}{self.d()}', f'r >= {7 + self.r.randrange(0, 2)}', f'r <= {7 + k * m}{self.d()}', f'r % {k} == {7 % k}')};"

    def model(self):
        k, b, m = self.r.randrange(1, 5), self.r.randrange(0, 5), self.r.randrange(0, 7)
        head = f"spec fn {self.name}_s(n: int) -> int decreases n {{ if n <= 0 {{ {b} }} else {{ {self.name}_s(n - 1) + {k} }} }}\n"
        post = self.c(f"{self.name}_s(n) == {b} + {k} * n{self.d()}", f"{self.name}_s(n) >= {b}{self.d()}", f"{self.name}_s(n) >= n{self.d()}")
        head += f"lemma {self.name}_l(n: int)\n    requires n >= 0\n    ensures {post}\n    decreases n\n{{ if n > 0 {{ {self.name}_l(n - 1); }} }}\n"
        return head, f"proof {{ {self.name}_l({m}); }}\n    assert {self.name}_s({self.c(m, m, m + 1, 0, -1)}) {self.c('==', '<=', '>=')} {b + k * m}{self.d()};"

    def refinement(self):
        lo, hi = lim(self.t)
        k = max(2, self.f.k(self.t))
        rule = self.c(f"self < {k}", f"self <= {k}", f"self != {k - 1}", f"self >= 1 && self < {k}", f"self % 2 == 0")
        head = f"type T{self.name} = {self.t} where {rule};\n"
        e = self.c(f"a % {k}", f"a & {self.f.k(self.t)}", "a", f"if {self.cond('a', 'b')} {{ {self.f.k(self.t)} }} else {{ a }}", f"{self.f.k(self.t)}")
        claim = self.c(f"q < {k}{self.d()}", f"q <= {k}{self.d()}", f"q != {k - 1}", f"q % 2 == {self.c(0, 1)}", f"w[p] {self.c('<', '<=', '!=')} {k}{self.d()}", f"forall |i in 0..3| w[i] <= {k}{self.d()}")
        return head, f"if !({self.c(self.cond('a', 'b'), rule.replace('self', 'a'))}) || p >= 3 {{ return; }}\n    let q: T{self.name} = {e};\n    let mut w: [T{self.name}; 3] = [q; 3];\n    w[{self.c('p', 1)}] = {self.c(e, 'b')};\n    assert {claim};"

    def record(self):
        rel = self.c("s.lo <= s.hi", "s.lo < s.hi", "s.lo != s.hi", f"s.lo <= {self.f.k(self.t)}")
        head = f"struct S{self.name} {{ lo: {self.t}, hi: {self.t} }} invariant |s| {rel}\n"
        writes = [self.c("s.hi = b;", "s.lo = a;", "s.lo = s.hi;", f"s.hi = {self.f.k(self.t)};", f"if {self.cond('a', 'b')} {{ s.lo = b; }}", f"s = S{self.name} {{ lo: b, hi: a }};", f"s.lo = s.lo & {self.f.k(self.t)};") for _ in range(self.r.randrange(0, 3))]
        claim = self.c(rel, "s.lo <= s.hi", "s.lo < s.hi", "s.lo == a", "s.hi == b", f"s.lo <= {self.f.k(self.t)}{self.d()}")
        return head, f"if !({self.c('a < b', 'a <= b', 'a != b', self.cond('a', 'b'))}) {{ return; }}\n    let mut s: S{self.name} = S{self.name} {{ lo: a, hi: b }};\n    " + "\n    ".join(writes + [f"assert {claim};"])

    def fill(self):
        n = self.r.randrange(2, 6)
        v = self.c("b", "b", f"(i as% {self.t})", f"(b ^ (i as% {self.t}))")
        w = {"b": "b", f"(i as% {self.t})": "j", f"(b ^ (i as% {self.t}))": "b"}[v]
        inv = self.c(f"forall |j in 0..i| z[j] == {w}", f"forall |j in 0..i| z[j] {self.c('<=', '>=')} {w}{self.d()}", f"forall |j in i..{n}| z[j] == a", f"i > 0 ==> z[0] == {self.c('b', '0')}")
        start, step = self.c(0, 0, 0, 1), self.c(1, 1, 1, 2)
        after = self.c(f"forall |j in {self.c(0, 0, 1)}..{n}| z[j] {self.c('==', '<=')} {w}{self.d()}", f"z[{self.r.randrange(n)}] == {self.c('b', 'a', str(self.r.randrange(4)))}", f"p < {n} ==> z[p] == {self.c('a', 'b', 'p')}", f"i == {n}")
        return "", f"let mut z: [{self.t}; {n}] = [a; {n}];\n    let mut i: usize = {start};\n    while i < {n} invariant i <= {n} && ({inv}) decreases {n} - i {{ z[i] = {v}; i += 1;{' if i < ' + str(n) + ' { i += 1; }' if step == 2 else ''} }}\n    assert {after};"

    def scan(self):
        n = self.r.randrange(2, 6)
        test = self.c("z[i] == b", "z[i] < b", "z[i] >= b", "z[i] != a")
        neg = {"z[i] == b": "z[j] != b", "z[i] < b": "z[j] >= b", "z[i] >= b": "z[j] < b", "z[i] != a": "z[j] == a"}[test]
        inv = self.c(f"forall |j in 0..i| {neg}", f"forall |j in 0..i| {neg}", "true", f"forall |j in 0..i| {test.replace('[i]', '[j]')}")
        after = self.c(f"i == {n} ==> forall |j in 0..{n}| {neg}", f"i < {n} ==> {test}", f"i == {n} || {test}", f"exists |j in 0..{n}| {test.replace('[i]', '[j]')}", f"forall |j in 0..{n}| {neg}", f"i <= {n}")
        return "", f"let mut z: [{self.t}; {n}] = [a; {n}];\n    if p < {n} {{ z[p] = {self.c('b', str(self.f.k(self.t)))}; }}\n    let mut i: usize = 0;\n    while i < {n} invariant i <= {n} && ({inv}) decreases {n} - i {{ if {test} {{ break; }} i += 1; }}\n    assert {after};"

    def text(self):
        head, body = self.c(self.call, self.call, self.lend, self.recursion, self.model, self.refinement, self.record, self.fill, self.scan)()
        return f"{head}fn {self.name}(a: {self.t}, b: {self.t}, p: usize) {{\n    {body}\n}}\n"


def program(seed, keep=None, count=16):
    r = random.Random(f"contracts {seed}")
    units = [Unit(r, f"f{i}") for i in range(count)]
    texts = [(u, u.text()) for u in units]
    return arith.driver(r, [(u, t) for u, t in texts], keep)
