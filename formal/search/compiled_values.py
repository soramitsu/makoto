"""Random value functions whose results the compiled program must share with the interpreter.

Many shapes follow a source pattern that the C back end replaces by a faster form, such as
saturating addition, bit counts, checked scaling, table lookups and slice comparison. In
half of the cases one token is changed, so that a pattern which matches too much is seen.

The back end applies most loop rewrites only when the whole program uses the 0.1 language.
Half of the programs therefore keep to it: they pass whole arrays instead of subslices and
have no break, continue, payload or 128-bit value.
"""
import random
import re

import arithmetic_claims as arith

WIDE = {**arith.BITS, "usize": 64, "u128": 128, "i128": 128}
CHANGES = [("<=", "<"), ("<", "<="), (">=", ">"), (">", ">="), ("==", "!="), ("&&", "||"), ("||", "&&"), ("+%", "-%"), ("-%", "+%"),
           ("a", "b"), ("b", "a"), ("0", "1"), ("1", "0"), ("1", "2"), ("2", "3"), ("MAX", "MIN"), ("&", "|"), ("^", "&"), (">>", "<<%"), ("true", "false")]
LATER = re.compile(r"\b(break|continue|Option|[ui]128)\b|&\w+\[")
TOKEN = re.compile(r"<<%|[<>=!]=|&&|\|\||[-+*]%|==>|>>|->|=>|\.\.|\w+|\S|\s+")


def lim(t):
    n = WIDE[t]
    return (-(2 ** (n - 1)), 2 ** (n - 1) - 1) if t[0] == "i" else (0, 2 ** n - 1)


def table(r, t):
    """Eleven values: both limits, neighbours of a power of two, and small or random ones."""
    lo, hi = lim(t)
    p = r.randrange(1, WIDE[t] - 1)
    near = [lo, lo + 1, hi, hi - 1, 0, 1, 2 ** p, 2 ** p - 1] + ([-1, -(2 ** p)] if lo else [])
    out = list(dict.fromkeys(near))
    r.shuffle(out)
    while len(out) < 11:
        out.append(r.randint(lo, hi) if r.random() < .5 else max(lo, min(hi, r.randint(-20, 40))))
    return out[:11]


def literal(t, x):
    return f"{t}::MIN" if x < 0 and x == lim(t)[0] else str(x)


class Unit:
    def __init__(self, r, name, plain=False):
        self.r, self.name, self.plain = r, name, plain
        self.t = r.choice(["u8", "u8", "u16", "u32", "u32", "u64", "u64", "usize", "i8", "i16", "i32", "i64", "u128", "i128"])
        self.out, self.helper, self.pair = self.t, "", ""

    def c(self, *xs):
        return self.r.choice(xs)

    def k(self):
        lo, hi = lim(self.t)
        return self.c(0, 1, 2, 3, 7, 8, 10, 16, 31, 64, 100, 127, hi, hi - 1, hi // 2, hi // 2 + 1, 2 ** self.r.randrange(WIDE[self.t] - 1))

    def cond(self, *names):
        names = names or ("a", "b")
        return f"{self.c(*names)} {self.c('<', '<=', '==', '!=', '>', '>=')} {self.c(*names, self.k())}"

    def changed(self, text):
        """One token of the text replaced by a near relative."""
        parts = TOKEN.findall(text)
        spaced = [0 < i < len(parts) - 1 and parts[i - 1].isspace() and parts[i + 1].isspace() for i in range(len(parts))]
        at = [(i, new) for i, x in enumerate(parts) for old, new in CHANGES if x == old and (x.isalnum() or spaced[i])]
        if not at:
            return text
        i, new = self.r.choice(at)
        parts[i] = new
        return "".join(parts)

    # Shapes. Each returns the body of a function of a, b: T, s: &[T] and p: usize. ----------

    def expression(self):
        if self.t not in arith.BITS:
            x, y = (f"(a {self.c('+%', '-%', '*%', '&', '|', '^')} {self.c('b', self.k())})" for _ in range(2))
            n = self.r.randrange(WIDE[self.t])
            return f"{x} {self.c('^', '+%', '*%', '-%')} ({y} {self.c('>>', '<<%')} {n})"
        f = arith.F(self.r, self.name)
        f.t, f.vars, f.arr = self.t, {"a": self.t, "b": self.t}, False
        lets = "".join(f.let()[1] + " " for _ in range(self.r.randrange(0, 3)))
        return lets + f.expr(3)

    def saturate(self):
        t = self.t
        rows = [f"if a > {t}::MAX - b {{ {t}::MAX }} else {{ a + b }}", "if a < b { 0 } else { a - b }", f"if b != 0 && a > {t}::MAX / b {{ {t}::MAX }} else {{ a * b }}",
                f"let x: {t} = a +% b; if x < a {{ {t}::MAX }} else {{ x }}", "if a > b { a - b } else { b - a }",
                f"if b > 0 && a > {t}::MAX - b {{ return {t}::MAX; }} if b < 0 && a < {t}::MIN - b {{ return {t}::MIN; }} a + b"]
        return self.c(*(rows[:5] if t[0] == "u" else [rows[4], rows[5], rows[5]]))

    def order(self):
        self.out = self.c("u8", "u32", "i32")
        x, y, z = self.r.sample([0, 1, 2], 3)
        return self.c(f"if a < b {{ {x} }} else if a == b {{ {y} }} else {{ {z} }}", f"if a < b {{ return {x}; }} if a > b {{ return {y}; }} {z}",
                      f"if a == b {{ return {x}; }} if b < a {{ {y} }} else {{ {z} }}")

    def select(self):
        return self.c("if a < b { a } else { b }", "if a <= b { b } else { a }", f"if a < {self.k()} {{ {self.k()} }} else if a > {self.k()} {{ {self.k()} }} else {{ a }}",
                      "let mut m: T = a; if b < m { m = b; } m".replace("T", self.t), f"if a == 0 || b == 0 {{ return 0; }} a *% b", f"if {self.cond()} {{ return {self.k()}; }} if {self.cond()} {{ a }} else {{ b }}")

    def truth(self):
        self.out = "bool"
        lo, hi = sorted((self.k(), self.k()))
        return self.c(f"{lo} <= a && a <= {hi}", f"a < {lo} || a > {hi}", f"(a -% {lo}) < {hi}", f"{self.cond()} && {self.cond()} || {self.cond()}", f"!({self.cond()}) && ({self.cond()} || {self.cond()})",
                      f"(a & {self.k()}) == 0 && b != {self.k()}", f"if {self.cond()} {{ return true; }} {self.cond()}", f"({self.cond()}) == ({self.cond()})", f"({self.cond()}) != ({self.cond()})")

    def width(self):
        n = WIDE[self.t]
        self.out = self.c("u32", "u64", self.t)
        o = self.out
        if n > lim(o)[1]:
            o = self.out = "u32"
        step = self.c("n = n / 2;", "n = n >> 1;", "n /= 2;", "n = n / 3;")
        return self.c(f"let mut n: {self.t} = a; let mut count: {o} = 0; while n > 0 invariant count <= {n} decreases n {{ if count == {n} {{ return {n}; }} {step} count += 1; }} count",
                      f"let mut n: {self.t} = a; let mut count: {o} = 0; for i in 0usize..{n} {{ if n & 1 == 1 {{ count = count +% 1; }} n = n >> 1; }} count",
                      f"let mut n: {self.t} = a; let mut count: {o} = 0; while n != 0 decreases n {{ if count < {n} {{ count += 1; }} n = n & (n -% 1); }} count")

    def scale(self):
        lo, hi = lim(self.t)
        k = self.c(2, 3, 10, 10, 16)
        cap = self.c(1, 2, 3, 5, 9)
        low = f"x < {-((-lo) // k)} || " if lo else ""
        return (f"let e: u64 = b as% u64; if e > {cap} {{ return 0; }} let mut x: {self.t} = a; let mut i: u64 = 0; while i < e invariant i <= e decreases e - i "
                f"{{ if {low}x > {hi // k} {{ return 0; }} x = x * {k}; i += 1; }} x")

    def ceiling(self):
        k = self.c("b", "b", 2, 3, 7, 8, 16, 100)
        zero = "if b <= 0 { return 0; } " if k == "b" else ""
        t = self.t
        return zero + self.c(f"if a <= 0 {{ 0 }} else {{ (a - 1) / {k} + 1 }}", f"if a % {k} == 0 {{ a / {k} }} else {{ a / {k} +% 1 }}", f"if a > {t}::MAX - ({k} - 1) {{ return 1; }} if a < 0 {{ return 2; }} (a + {k} - 1) / {k}",
                             f"a - a % {k}", f"a / {k} * {k}", f"(a % {k}) ^ (a / {k})")

    def fold(self):
        w = self.out = self.c("u64", "u64", "u32", self.t, "usize")
        x = f"(s[i] as% {w})"
        keep = "n = n +% 1;"
        test = self.c(f"s[i] {self.c('==', '<', '>=', '!=')} {self.c('a', self.k())}", f"(s[i] & {self.k()}) == 0", "s[i] == a || s[i] == b", "s[i] >= a && s[i] <= b", "i > 0 && s[i] == s[i - 1]")
        body = self.c(f"n = n +% {x};", f"n = n ^ {x};", f"if {test} {{ {keep} }}", f"if {test} {{ {keep} }}", f"if {x} > n {{ n = {x}; }}", f"n = (n *% 31) +% {x};",
                      f"if {test} {{ break; }} {keep}", f"if {test} {{ continue; }} n = n +% {x};", f"if {test} {{ return i as% {w}; }}", f"n = n +% (if {test} {{ {x} }} else {{ 1 }});")
        lo = self.c("0", "0", "0", "(if p < s.len() { p } else { s.len() })")
        return f"let mut n: {w} = {self.c(0, 0, 1)}; for i in {lo}..s.len() {{ {body} }} n"

    def reduce(self):
        """Loops that the back end may run in groups: checked sums, counts and searches."""
        kind = self.c("sum", "sum", "count", "count", "find", "find", "skip")
        end, start = self.c(("s.len()", "0"), ("s.len()", "p"), ("p", "0"))
        head = "if p > s.len() || s.len() > 1000 { return 0; } "
        loop = f"let mut i: usize = {start}; while i < {end} invariant i <= s.len()"
        test = f"s[i] {self.c('==', '!=', '<', '<=', '>', '>=')} {self.c('a', self.k())}"
        if kind == "sum":
            self.t = self.c("u8", "u8", "u16", "u16", "u32")
            self.out, first = self.c("u64", "usize"), self.c(0, 0, 5)
            return f"{head}let mut n: {self.out} = {first}; {loop} && n <= {first} + i * {lim(self.t)[1]} decreases s.len() - i {{ n += s[i] as {self.out}; i += 1; }} n"
        if kind == "count":
            self.out = self.c("usize", "u64", "u32", "i32", "u16")
            return f"{head}let mut n: {self.out} = 0; {loop} && 0 <= n && n <= i decreases s.len() - i {{ if {test} {{ n += 1; }} i += 1; }} n"
        self.out = "usize"
        if kind == "find":
            return head + loop + self.c(f" decreases s.len() - i {{ if {test} {{ return i; }} i += 1; }} 1001", f" decreases s.len() - i {{ if {test} {{ break; }} i += 1; }} i",
                                        f" decreases s.len() - i {{ if {test} {{ i += 1; }} else {{ break; }} }} i")
        x = f"x {self.c('==', '!=', '<')} {self.c('a', self.k())}"
        return f"{head}{loop} decreases s.len() - i {{ let x: {self.t} = s[i]; i += 1; if {x} {{ {self.c('break;', 'return i;')} }} }} i"

    def scan(self):
        """Loops over two views of the same slice."""
        self.out = self.c("bool", "usize", "u8")
        good, bad = {"bool": ("true", "false"), "usize": ("99", "i"), "u8": ("1", "0")}[self.out]
        loop = self.c(f"for i in 0usize..p {{ if x[i] != y[i] {{ return {bad}; }} }} {good}",
                      f"let mut i: usize = 0; while i < p invariant i <= p decreases p - i {{ if x[i] {self.c('!=', '<', '>')} y[i] {{ return {bad}; }} i += 1; }} {good}",
                      f"for i in 0usize..p {{ if x[i] < y[i] {{ return {good}; }} if x[i] > y[i] {{ return {bad}; }} }} {good}")
        if self.plain:
            self.pair = "\n    requires s.len() == o.len() && p <= s.len()\n"
            return loop.replace("x[", "s[").replace("y[", "o[")
        head = f"fn {self.name}_h(x: &[{self.t}], y: &[{self.t}], p: usize) -> {self.out}\n    requires x.len() == p && y.len() == p\n"
        self.helper = head + "{\n    " + (self.changed(loop) if self.r.random() < .5 else loop) + "\n}\n"
        return f"if p > s.len() {{ return {good}; }} {self.name}_h(&s[0..p], &s[s.len() - p..s.len()], p)"

    def rank(self):
        """The order of two whole slices, as less = 0, equal = 1 and greater = 2."""
        self.out = "u8"
        x, y, z = self.c((0, 1, 2), (0, 1, 2), (0, 1, 2), (2, 1, 0), (0, 2, 1))
        code = (f"let mut i: usize = 0; while i < x.len() && i < y.len() decreases x.len() - i {{ if x[i] < y[i] {{ return {x}; }} if x[i] > y[i] {{ return {z}; }} i += 1; }} "
                f"if i < x.len() {{ return {z}; }} if i < y.len() {{ return {x}; }} {y}")
        if self.plain:
            self.pair = " "
            return re.sub(r"\bx\b", "s", re.sub(r"\by\b", "o", code))
        self.helper = f"fn {self.name}_h(x: &[{self.t}], y: &[{self.t}]) -> u8 {{\n    {self.changed(code) if self.r.random() < .3 else code}\n}}\n"
        return f"if p > s.len() {{ return 9; }} {self.name}_h(&s[0..p], &s[{self.c('0', 'p', 's.len() - p')}..s.len()])"

    def lookup(self):
        n = self.c(4, 8, 16)
        self.out = o = self.c("u8", "u32", "u64", "bool")
        rows = ", ".join(self.c("true", "false") if o == "bool" else str(self.r.randrange(200)) for _ in range(n))
        return self.c(f"let z: [{o}; {n}] = [{rows}]; z[(a & {n - 1}) as usize]", f"let z: [{o}; {n}] = [{rows}]; if a < 0 || a >= {n} {{ return z[0]; }} z[a as usize]") if self.t[0] == "u" else f"let z: [{o}; {n}] = [{rows}]; z[(a as% u8 & {n - 1}) as usize]"

    def polynomial(self):
        self.t = self.out = t = self.c("u8", "u16", "u32", "u64")
        k, top = self.r.randrange(1, lim(t)[1]), 2 ** (WIDE[t] - 1)
        n = self.c(8, 8, 7, 4, 16)
        step = self.c(f"if x & 1 == 1 {{ x = (x >> 1) ^ {k}; }} else {{ x = x >> 1; }}", f"if x & {top} != 0 {{ x = (x <<% 1) ^ {k}; }} else {{ x = x <<% 1; }}", f"x = (x >> 1) ^ (if x & 1 == 1 {{ {k} }} else {{ 0 }});")
        return self.c(f"let mut x: {t} = a ^ b; for i in 0usize..{n} {{ {step} }} x", f"let mut x: {t} = a; for i in 0usize..s.len() {{ x = x ^ s[i]; for j in 0usize..{n} {{ {step} }} }} x")

    def store(self):
        """Writes into a local array, then a digest of it."""
        n = self.c(5, 6, 8)
        t = self.t
        loop = self.c(f"for i in 0usize..{n} {{ z[i] = {self.c('a', 'b', 'a ^ b', str(self.k()))}; }}", f"for i in p..{n} {{ z[i] = a; }}", f"for i in 1usize..{n} {{ z[i] = z[i - 1] +% {self.c('a', 'b', 1)}; }}", f"for i in 0usize..{n - 1} {{ z[i] = z[i + 1]; }}",
                      f"for i in 0usize..{n} {{ if i < s.len() {{ z[i] = s[i]; }} }}", f"for i in 0usize..{n // 2} {{ let q: {t} = z[i]; z[i] = z[{n - 1} - i]; z[{n - 1} - i] = q; }}", f"if p < {n} {{ z[p] = b; }}")
        seed = ", ".join(self.c("a", "b", str(self.k())) for _ in range(n))
        self.out = "u64"
        return f"let mut z: [{t}; {n}] = [{seed}]; {loop} let mut h: u64 = 7; for i in 0usize..{n} {{ h = (h *% 1099511628211) ^ (z[i] as% u64); }} h"

    def choice(self):
        t = self.t
        x = f"let x: Option<{t}> = if {self.cond()} {{ Some({self.c('a', 'b', 'a ^ b')}) }} else {{ None }};"
        return self.c(x + f" match x {{ Some(v) => v +% {self.c('b', 1)}, None => {self.c('a', 'b', self.k())} }}",
                      x + f" let y: Option<{t}> = if {self.cond()} {{ x }} else {{ Some({self.k()}) }}; match y {{ Some(v) => if v == b {{ a }} else {{ v }}, None => {self.k()} }}",
                      f"let mut n: {t} = a; let mut i: u8 = 0; while i < {self.c(1, 3, 9)} decreases 255 - i {{ i += 1; if {self.cond('n', 'b')} {{ continue; }} n = n {self.c('+%', '^', '-%')} {self.c('b', self.k())}; if {self.cond('n', 'a')} {{ break; }} }} n")

    def convert(self):
        u = self.out = self.c(*[x for x in WIDE if x != self.t])
        lo, hi = max(lim(self.t)[0], lim(u)[0]), min(lim(self.t)[1], lim(u)[1])
        return self.c(f"a as% {u}", f"((a ^ b) as% {u}) *% (b as% {u})", f"if a < {literal(self.t, lo) if lo else 0} || a > {hi} {{ return 0; }} a as {u}", f"((a as% {u}) >> 1) +% (b as% {u})")

    def text(self):
        shapes = [self.expression, self.expression, self.saturate, self.order, self.select, self.truth, self.width, self.scale, self.ceiling, self.fold, self.fold, self.reduce, self.reduce, self.reduce, self.scan, self.scan, self.rank, self.lookup, self.polynomial, self.store, self.choice, self.convert]
        while True:
            self.__init__(self.r, self.name, self.plain)
            body = self.r.choice(shapes)()
            if self.r.random() < .5:
                body = self.changed(body)
            other = f"o: &[{self.t}], " if self.pair else ""
            text = self.helper + f"fn {self.name}(a: {self.t}, b: {self.t}, s: &[{self.t}], {other}p: usize) -> {self.out}{self.pair or ' '}{{\n    {body}\n}}\n"
            if not self.plain or not LATER.search(text):
                return text


def program(seed, keep=None, count=8):
    r = random.Random(seed)
    plain = seed % 2 == 1
    units = [Unit(r, f"f{i}", plain) for i in range(count)]
    texts = [u.text() for u in units]
    use = [(u, x) for u, x in zip(units, texts) if keep is None or u.name in keep]
    out, calls = "".join(x for _, x in use), ""
    for u, text in use:
        long = "s.len()" in text or bool(u.pair)
        call = f"{u.name}(a, b, &w, {'&o, ' if u.pair else ''}p)" if long and plain else f"{u.name}(v[i], v[j], &v, p)" if plain else f"{u.name}(v[i], v[j], &w[m..m + n], p)" if long else f"{u.name}(v[i], v[j], &v[0..n], p)"
        value = f"(if {call} {{ 1u64 }} else {{ 0u64 }})" if u.out == "bool" else f"({call} as% u64)" if u.out != "u64" else call
        high = f" h = h ^ (({call} >> 64) as% u64);" if u.out.endswith("128") else ""
        step = f"h = (h *% 1000003) ^ {value};{high}"
        if long and plain:
            out += (f"fn run_{u.name}(from: u64, a: {u.t}, b: {u.t}, w: &[{u.t}], o: &[{u.t}]) -> u64\n    requires w.len() == o.len()\n{{\n    let mut h: u64 = from;\n"
                    f"    for j in 0usize..4 {{ let p: usize = if j == 0 {{ 0 }} else if j == 1 {{ w.len() / 2 }} else {{ w.len() }}; {step} }}\n    h\n}}\n")
        out += f"fn all_{u.name}() uses io {{\n    let v: [{u.t}; 11] = [{', '.join(literal(u.t, x) for x in table(r, u.t))}];\n    let mut h: u64 = 0;\n"
        if long:
            # Long runs of one value with a few others, so that grouped loops run and also stop.
            q, z = r.choice([7, 31, 90, 150, 211]), r.randrange(1, 7)
            if plain:
                out += "    for i in 0usize..4 { for j in 0usize..3 {\n"
                for n in (1, 3, 9, 17, r.randrange(18, 64), 65, r.randrange(66, 140), 190):
                    at = r.randrange(n)
                    out += (f"        {{ let mut w: [{u.t}; {n}] = [v[i]; {n}]; for k in 0usize..{n} {{ if k % {q} == {z} {{ w[k] = v[k % 11]; }} }} let mut o: [{u.t}; {n}] = w; if j == 1 {{ o[{at}] = v[i + 1]; }} "
                            f"h = run_{u.name}(h, v[i + j], v[j * 2], &w, &o); }}\n")
                out += f"    }} }}\n    print_str(\"{u.name} \"); print_uint(h); println();\n}}\n"
                calls += f"    all_{u.name}();\n"
                continue
            out += (f"    let sizes: [usize; 9] = [0, 1, 3, 9, 17, 65, {r.randrange(18, 64)}, {r.randrange(66, 140)}, 190];\n"
                    f"    for i in 0usize..4 {{\n        let mut w: [{u.t}; 200] = [v[i]; 200];\n        for k in 0usize..200 {{ if k % {q} == {z} {{ w[k] = v[k % 11]; }} }}\n"
                    f"        for j in 0usize..4 {{ for g in 0usize..9 {{ let n: usize = sizes[g]; let m: usize = (i + j * 2) % 10; let p: usize = if j == 0 {{ 0 }} else if j == 1 {{ n / 2 }} else if j == 2 {{ n }} else {{ g }}; {step} }} }}\n    }}\n")
        else:
            out += f"    for i in 0usize..11 {{ for j in 0usize..11 {{ for p in 0usize..5 {{ let n: usize = (i * j + p) % 12; {step} }} }} }}\n"
        out += f"    print_str(\"{u.name} \"); print_uint(h); println();\n}}\n"
        calls += f"    all_{u.name}();\n"
    return out + "fn main() uses io {\n" + calls + "}\n"
