"""Random near-true claims about slices, records, options, enums, vectors and 128-bit values.

Every unit `fN` consists of the entry function `fN(a, b, i, j)` and its helpers `fN_*`.
The claims read through element writes, subslice loans, field updates and matches. About
one in three names a neighbouring element, field or bound, so it is false for some input.
"""
import random
import re


class Unit:
    def __init__(self, r, name):
        self.r, self.name = r, name
        self.t = r.choice(["u8", "u32", "u32", "u64", "i32", "i64"])

    def c(self, *xs):
        return self.r.choice(xs)

    def d(self):
        x = self.c(0, 0, 0, 0, 0, 1, -1, 2)
        return f" + {x}" if x > 0 else f" - {-x}" if x < 0 else ""

    def eq(self):
        return self.c("==", "==", "==", "==", "!=", "<=")

    def at(self, n):
        return self.c("i", "j", str(self.r.randrange(n)), str(self.r.randrange(n)))

    def writes(self):
        """Element writes into an array, with reads through them."""
        t, n = self.t, self.r.randrange(2, 7)
        ws = [f"z[{self.at(n)}] = {self.c('a', 'b', f'z[{self.at(n)}]', '7')};" for _ in range(self.r.randrange(1, 4))]
        if self.r.random() < .4:
            ws.insert(self.r.randrange(len(ws) + 1), f"if {self.c('a < b', 'i == j', 'i < j', 'a == b')} {{ {ws[0]} }}")
        return "", (f"if i >= {n} || j >= {n} {{ return; }}\n    let mut z: [{t}; {n}] = [{', '.join(self.c('a', 'b', '3') for _ in range(n))}];\n    " + "\n    ".join(ws),
                    [f"z[{self.at(n)}] {self.eq()} {self.c('a', 'b', '7', f'z[{self.at(n)}]')}", f"i != j ==> z[i] {self.eq()} {self.c('a', 'b', 'z[j]')}", f"i == j ==> z[i] {self.eq()} z[j]",
                     f"forall |k in 0..{n}| k != i && k != j ==> z[k] {self.eq()} {self.c('a', 'b', '3', 'z[k]')}", f"z.len() == {n}{self.d()}", f"exists |k in 0..{n}| z[k] == {self.c('a', 'b')}"])

    def slice(self):
        """A function that writes through a slice, called on part of an array."""
        t, n = self.t, self.r.randrange(4, 9)
        lo = self.r.randrange(0, n - 2)
        hi = self.r.randrange(lo + 2, n + 1)
        k = self.r.randrange(hi - lo)
        post = self.c(f"s[{k}] == x", "s[p] == x", f"s[0] {self.eq()} old(s)[0]", "forall |q in 0..s.len()| q != p ==> s[q] == old(s)[q]", f"s[1] == {self.c('x', 'old(s)[1]')}", "s.len() == old(s).len()", "s@ == old(s)@.update(p as int, x)")
        more = self.c("", "", f"    ensures {self.c('s[p] == x', 'forall |q in 0..s.len()| q != p ==> s[q] == old(s)[q]')}\n")
        body = self.c("s[p] = x;", "s[p] = x;", f"if s[p] {self.c('<', '==')} x {{ s[p] = x; }}", "slice_swap(&mut s, p, 0);")
        head = f"fn {self.name}_w(s: &mut [{t}], p: usize, x: {t})\n    requires p < s.len() && s.len() >= 2\n    ensures {post}\n{more}{{ {body} }}\n"
        at = self.c("i", "j", str(k))
        call = f"{self.name}_w(&mut z[{lo}..{hi}], {at}, {self.c('a', 'b')});"
        q = lambda: self.c(f"z[{lo} + {at}]" if at != str(k) else f"z[{lo + k}]", f"z[{self.r.randrange(n)}]", f"z[{lo}]", f"z[{hi - 1}]", f"z[{min(hi, n - 1)}]", f"z[{max(lo - 1, 0)}]")
        return head, (f"if i >= {hi - lo} || j >= {hi - lo} {{ return; }}\n    let mut z: [{t}; {n}] = [{self.c('a', '5')}; {n}];\n    z[{self.r.randrange(n)}] = b;\n    {call}{self.c('', '', chr(10) + '    ' + call)}",
                      [f"{q()} {self.eq()} {self.c('a', 'b', '5')}", f"{q()} {self.eq()} {q()}", f"z.len() == {n}", f"i != j ==> z[{lo} + j] {self.eq()} {self.c('a', '5', 'b')}"])

    def part(self):
        """Lengths and elements of subslices, read by a helper."""
        t, n = self.t, self.r.randrange(4, 12)
        post = self.c("result == s[p]", "result == s@.subrange(p as int, s.len())[0]", f"result {self.c('==', '<=')} s[p]{self.d()}", "exists |q in 0..s.len()| s[q] == result")
        head = f"fn {self.name}_g(s: &[{t}], p: usize) -> {t}\n    requires p < s.len()\n    ensures {post}\n{{ s[p] }}\n"
        lo, hi = self.c("i", "0", "1"), self.c("j", str(n), str(n - 1))
        p = self.c("0", "0", "1", "j - i - 1")
        return head, (f"if i >= j || j > {n}{self.c('', ' || j < i + 2')} {{ return; }}\n    let mut z: [{t}; {n}] = [a; {n}];\n    z[i] = b;\n    if {p.replace('j - i - 1', '0')} >= {hi} - {lo} {{ return; }}\n    let r: {t} = {self.name}_g(&z[{lo}..{hi}], {p});",
                      [f"r {self.eq()} {self.c('a', 'b')}", f"r == a || r == b", f"r {self.eq()} z[{lo} + {p}]" if p != "j - i - 1" else f"r {self.eq()} z[j - 1]", f"r {self.eq()} z[{p}]", f"z@.subrange({lo} as int, {hi} as int).len() == {hi} - {lo}{self.d()}", f"a == b ==> r == {self.c('a', 'b')}", f"forall |q in 0..{hi} - {lo}| z@.subrange({lo} as int, {hi} as int)[q] {self.eq()} z[q{self.c('', ' + ' + str(lo))}]"])

    def record(self):
        """Records with array and record fields, read after nested writes and moves."""
        t, m = self.t, self.r.randrange(2, 5)
        A, B = f"A{self.name}", f"B{self.name}"
        head = f"struct {A} {{ x: {t}, y: {t}, w: [{t}; {m}] }}\nstruct {B} {{ p: {A}, q: {A}, n: usize }}\n"
        if self.r.random() < .5:
            post = self.c("s.p.x == x", "s.p.y == old(s).p.y", "s.q == old(s).q", "s.p == old(s).p", "s.n == old(s).n", "s.p.w == old(s).p.w", f"s.q.x {self.eq()} old(s).p.x")
            head += f"fn {self.name}_u(s: &mut {B}, x: {t})\n    ensures {post}\n    ensures {self.c('s.q == old(s).q', 's.n == old(s).n', 's.p.x == x')}\n{{ s.p.x = x; {self.c('', '', 's.n = s.n +% 1;', 's.q.y = x;')} }}\n"
            call = f"{self.name}_u(&mut s, {self.c('a', 'b')});"
        else:
            call = ""
        f = lambda: self.c("s.p.x", "s.p.y", "s.q.x", "s.q.y", f"s.p.w[{self.at(m)}]", f"s.q.w[{self.at(m)}]")
        ws = [self.c(f"{f()} = {self.c('a', 'b', '9')};", f"{f()} = {f()};", f"let g{self.r.randrange(10 ** 6)}: {A} = mem_replace(&mut s.p, {A} {{ x: b, y: a, w: s.q.w }});", f"s.q = {A} {{ x: b, y: a, w: s.p.w }};", "s.n = i;", call or "s.n = j;") for _ in range(self.r.randrange(1, 4))] + ([call] if call else [])
        return head, (f"if i >= {m} || j >= {m} {{ return; }}\n    let mut s: {B} = {B} {{ p: {A} {{ x: a, y: b, w: [a; {m}] }}, q: {A} {{ x: b, y: a, w: [b; {m}] }}, n: 0 }};\n    " + "\n    ".join(ws),
                      [f"{f()} {self.eq()} {self.c('a', 'b', '9')}", f"{f()} {self.eq()} {f()}", "s.p == s.q", f"s.p.x == s.q.x ==> {f()} == {f()}", f"s.n == {self.c('0', 'i', 'j', '1')}", f"i != j ==> s.p.w[i] {self.eq()} s.p.w[j]"])

    def option(self):
        """Options and enums with payloads: construction, matching and contracts by case."""
        t = self.t
        if self.r.random() < .5:
            test = self.c("a < b", "a == b", "a >= b", f"a > {self.c(0, 3)}")
            post = self.c(f"match result {{ Some(v) => v == {self.c('a', 'b')}, None => !({test}) }}", f"match result {{ Some(v) => {test}, None => {self.c('true', 'a == b', f'!({test})')} }}", f"{test} ==> result == Some({self.c('a', 'b')})", f"result == None ==> !({test})", "result != None")
            head = f"fn {self.name}_o(a: {t}, b: {t}) -> Option<{t}>\n    ensures {post}\n{{ if {test} {{ Some({self.c('a', 'a', 'b')}) }} else {{ None }} }}\n"
            return head, (f"let o: Option<{t}> = {self.name}_o({self.c('a, b', 'b, a', 'a, a')});\n    let r: {t} = match o {{ Some(v) => v, None => {self.c('a', 'b', '1')} }};",
                          [f"r {self.eq()} {self.c('a', 'b')}", "r == a || r == b", f"o == None || o == Some({self.c('a', 'b', 'r')})", f"o == Some({self.c('a', 'b')}) ==> {self.c(test, 'r == a', 'r == b')}", f"match o {{ Some(v) => v {self.eq()} r, None => {self.c('true', 'r == b', 'a == b')} }}"])
        E = f"E{self.name}"
        head = f"enum {E} {{ One({t}), Two({t}, {t}), Nil }}\n"
        make = f"if {self.c('a < b', 'i < j', 'a == b')} {{ {E}::One({self.c('a', 'b')}) }} else if {self.c('i == 0', 'b == 0', 'a < b')} {{ {E}::Two(a, b) }} else {{ {E}::Nil }}"
        return head, (f"let e: {E} = {make};\n    let r: {t} = match e {{ {E}::One(x) => x, {E}::Two(x, y) => {self.c('x', 'y')}, {E}::Nil => {self.c('a', 'b', '2')} }};",
                      [f"r {self.eq()} {self.c('a', 'b')}", "r == a || r == b", f"match e {{ {E}::One(x) => {self.c('x == r', 'a < b', 'x == a', 'x == b')}, {E}::Two(x, y) => {self.c('x == a', 'y == b', 'x == r', 'x == y')}, {E}::Nil => {self.c('true', 'r == a', 'a >= b')} }}", f"e == {E}::Nil ==> {self.c('a >= b', 'r == 2', 'i >= j', 'a == b')}"])

    def wide(self):
        """128-bit arithmetic around the 64-bit limits."""
        w = self.c("u128", "u128", "i128")
        n = self.c("64", "32", "63", "127", "8")
        x = f"(a as% {w})"
        y = f"(b as% {w})"
        e = self.c(f"{x} +% {y}", f"{x} *% {y}", f"{x} & {y}", f"({x} <<% {n}) | {y}", f"{x} >> {n}", f"{x} -% {y}", f"if {x} < {y} {{ {x} }} else {{ {y} }}", f"{x} % {self.c(3, 10, 2 ** 64)}")
        big = self.c(2 ** 64, 2 ** 64 - 1, 2 ** 127 - 1, 2 ** 63, 0, 255)
        return "", (f"let r: {w} = {e};" + self.c("", f"\n    let q: u64 = r as% u64;\n    if r >= {2 ** 64} || r < 0 {{ return; }}"),
                    [f"r {self.c('<', '<=', '>=', '!=')} {big}{self.d()}", f"r {self.c('==', '<=', '>=')} {self.c(x, y)}{self.d()}", f"a == b ==> r {self.eq()} {self.c('0', x)}", f"a >= 0 && b >= 0 ==> r {self.c('==', '<=', '>=')} {self.c('a + b', 'a * b', 'a', 'b', 'a - b')}{self.d()}", f"r % {self.c(2, 3, 10)} {self.c('<', '<=')} {self.c(1, 2, 3, 9)}"])

    def loop(self):
        """Loops that leave early or skip an element, with invariants about the visited part."""
        t, n = self.t, self.r.randrange(3, 7)
        test = self.c("z[k] == b", "z[k] != b", "z[k] < b")
        act = self.c(f"if {test} {{ continue; }} c += 1;", f"if {test} {{ break; }} c += 1;", f"c += 1; if {test} {{ continue; }} c += 1;", f"if {test} {{ c = k; continue; }}", f"if {test} {{ z[k] = a; continue; }} c += 1;")
        inv = self.c("c <= k", "c <= 2 * k", "c == k", f"c <= k{self.d()}", "c <= 2 * k && z.len() > 0", "forall |q in 0..k| z[q] != b")
        return "", (f"if i >= {n} {{ return; }}\n    let mut z: [{t}; {n}] = [a; {n}];\n    z[i] = b;\n    let mut c: usize = 0;\n    for k in 0usize..{n} invariant {inv} {{ {act} }}",
                    [f"c {self.c('<', '<=', '==')} {self.c(n - 1, n, 2 * n)}{self.d()}", f"z[i] {self.eq()} {self.c('a', 'b')}", f"a == b ==> c {self.eq()} {self.c('0', str(n))}", f"forall |q in 0..{n}| z[q] {self.eq()} {self.c('a', 'b')}", f"c >= {self.c(0, 1)}"])

    def vector(self):
        """A vector that is filled, moved into a record and changed there."""
        t = self.t
        S = f"V{self.name}"
        head = f"struct {S} {{ v: Vec<{t}>, n: usize }}\n"
        post = self.c("v.len() == old(v).len() + 1", "v@ == old(v)@.push(x)", "v[old(v).len()] == x", "old(v).len() > 0 ==> v[0] == old(v)[0]", "capacity(v) == capacity(old(v))", "v.len() >= old(v).len()")
        head += f"fn {self.name}_p(v: &mut Vec<{t}>, x: {t})\n    requires v.len() < capacity(v)\n    ensures {post}\n    ensures {self.c('v@ == old(v)@.push(x)', 'v.len() == old(v).len() + 1', 'true')} && capacity(v) == capacity(old(v))\n{{ vec_push(&mut v, x); }}\n"
        push = lambda x: self.c(f"vec_push(&mut v, {x});", f"vec_push(&mut v, {x});", f"{self.name}_p(&mut v, {x});")
        rest = self.c("", "", f"if v.len() >= 2 {{ let g: {t} = vec_remove(&mut v, {self.c(0, 1)}); }}", f"if i < v.len() {{ v[i] = {self.c('a', 'b')}; }}")
        rec = self.r.random() < .4
        tail = f"\n    let mut s: {S} = {S} {{ v: v, n: 2 }};\n    if i < s.v.len() {{ s.v[i] = {self.c('a', 'b')}; }}" if rec else ""
        v = "s.v" if rec else "v"
        g = lambda k: f"({v}.len() > {k} ==> {v}[{k}] {self.eq()} {self.c('a', 'b')})"
        return head, (f"let mut v: Vec<{t}> = vec_new();\n    let ok: bool = vec_try_reserve(&mut v, 4);\n    if !ok {{ return; }}\n    {push('a')}\n    {push('b')}\n    {rest}{tail}",
                      [f"{v}.len() {self.c('==', '<=', '>=')} {self.c(1, 2, 2, 3)}", g(0), g(1), f"{v}@ == [a, b]@", f"capacity({v}) >= {self.c(4, 4, 5)}", f"{v}.len() <= capacity({v})", f"i < {v}.len() ==> {v}[i] {self.eq()} {self.c('a', 'b')}"])

    def text(self):
        head, (body, claims) = self.c(self.writes, self.writes, self.slice, self.slice, self.part, self.record, self.record, self.option, self.option, self.wide, self.loop, self.vector)()
        uses = " uses alloc" if "vec_try_reserve" in body else ""
        picked = self.r.sample(claims, min(len(claims), self.r.randrange(2, 6)))
        return f"{head}fn {self.name}(a: {self.t}, b: {self.t}, i: usize, j: usize){uses} {{\n    {body}\n    " + "\n    ".join(f"assert {x};" for x in picked) + "\n}\n"


def program(seed, drop=frozenset(), count=6):
    """`drop` names units, assertions and ensures clauses to leave out, as `blame` does."""
    r = random.Random(f"collections {seed}")
    units = [Unit(r, f"f{n}") for n in range(count)]
    texts = [(u, u.text()) for u in units]
    out, calls = "", ""
    for u, text in texts:
        if (u.name,) in drop:
            continue
        lines, name, seen = [], "", {}
        for line in text.splitlines():
            if line.startswith("fn "):
                name = line[3:line.index("(")]
            for word, end in (("    assert ", ";"), ("    ensures ", "")):
                if line.startswith(word):
                    seen[name, word] = k = seen.get((name, word), 0) + 1
                    if (name, word.strip(), k) in drop:
                        line = f"{word}true{end}"
            lines.append(line)
        top = {"u8": 255, "u32": 2 ** 32 - 1, "u64": 2 ** 64 - 1, "i32": 2 ** 31 - 1, "i64": 2 ** 63 - 1}[u.t]
        low = f"{u.t}::MIN" if u.t[0] == "i" else "2"
        out += "\n".join(lines) + (f"\nfn all_{u.name}() uses alloc {{\n    let v: [{u.t}; 6] = [0, 1, 3, 7, {top}, {low}];\n    for x in 0usize..6 {{ for y in 0usize..6 {{ for i in 0usize..5 {{ for j in 0usize..5 {{ {u.name}(v[x], v[y], i, j); }} }} }} }}\n"
                                   f"    {u.name}(v[1], v[2], {r.randrange(5, 12)}, {r.randrange(5, 12)});\n}}\n")
        calls += f"    all_{u.name}();\n"
    return out + "fn main() uses alloc {\n" + calls + "}\n"


def claims(text):
    """The number of assertions and ensures clauses that are not `true`."""
    return len(re.findall(r"^    (?:assert|ensures) (?!true\b)", text, re.M))


def blame(found):
    """What to leave out because of the open obligations: a claim, or else the whole unit."""
    sites, out = {}, set()
    names = [(o, re.match(r"main::(\w+)(?:#s(\d+)\.\w+\.(\d+)$)?", o["id"]).groups()) for o in found]
    for o, (name, site, _) in names:
        if o["class"] == "assert":
            sites.setdefault(name, set()).add(int(site))
    for o, (name, site, k) in names:
        if o["replayed"]:
            continue
        if o["class"] == "assert":
            out.add((name, "assert", sorted(sites[name]).index(int(site)) + 1))
        elif o["class"] == "postcondition" and k:
            out.add((name, "ensures", int(k)))
        else:
            out.add((name.removeprefix("all_").split("_")[0],))
    return out
