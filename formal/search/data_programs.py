"""Random 0.2 source programs whose accesses are guarded, so that most obligations can be proved."""
import random

HELPERS = '''
struct Word { n: u64 }
struct Pair { x: Vec<u64>, y: Option<Word>, z: [u64; 3] }
enum Shape { One(u64), Many(Vec<u64>), Nil, Two(Word, Vec<u64>) }

fn bump(p: &mut u64, q: &u64) { p = q; }
fn clear(p: &mut Option<Word>) { p = None; }
fn fill(p: &mut Option<Word>, n: u64) { p = Some(Word { n: n }); }
fn both(p: &mut [u64], q: &mut [u64]) { if 0 < p.len() { p[0] = 1; } if 0 < q.len() { q[0] = 2; } }
fn first(p: &[u64]) -> u64 { if 0 < p.len() { p[0] } else { 5 } }
fn peek(p: &Word) -> u64 { p.n }
fn set(p: &mut Word, n: u64) { p.n = n; }
fn cut(p: &mut Vec<u64>) { if 0 < p.len() { let x: u64 = vec_remove(&mut p, 0); } }
fn cut_all(p: &mut Vec<u64>, n: usize) -> u64 { if n < p.len() { p = empty(); } 6 }
fn wipe(p: &mut [Option<Word>]) { if 0 < p.len() { p[0] = None; } }
fn change(p: &mut Shape, n: u64) { p = if n < 3 { Shape::Nil } else { Shape::One(n) }; }
fn empty() -> Vec<u64> { vec_new() }
'''

class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed); self.n = 0; self.binds = []; self.vecs = []; self.frozen = []; self.depth = 0; self.loops = 0; self.moved = False
    def c(self, *xs): return self.r.choice(xs)
    def fresh(self, p="t"):
        self.n += 1; return f"{p}{self.n}"
    def idx(self): return self.c("i", "j", "k", "0", "1", "2")
    # Vec and slice-like places with u64 elements.
    def vec(self):
        if self.vecs and self.r.random() < .4: return self.c(*self.vecs)
        return self.c("v", "v", "v", "s.x", "u")
    def loose(self):
        for _ in range(9):
            v = self.vec()
            if v not in self.frozen or self.r.random() < .08: return v
        return "a_"
    def store(self, v):
        self.frozen.append(v); out = self.rhs(); self.frozen.pop(); return out
    def arr(self): return self.c("a", "s.z")
    def opt(self): return self.c("o", "o", "m")
    def read(self):
        k = self.r.randrange(9); i = self.idx()
        if self.binds and self.r.random() < .4: return self.c(*self.binds)
        if k < 4: v = self.vec(); return f"(if {i} < {v}.len() {{ {v}[{i}] }} else {{ {self.r.randrange(9)} }})"
        if k == 8 and self.loops == 0: v = self.vec(); return f"(if {i} < {v}.len() {{ {v}[{i}] }} else {{ return {self.r.randrange(9)}; }})"
        if k == 4: a = self.arr(); return f"(if {i} < {a}.len() {{ {a}[{i}] }} else {{ 3 }})"
        if k == 5: return f"first(&{self.vec()})"
        if k == 6: return f"({self.vec()}.len() as u64)"
        return str(self.r.randrange(9))
    def rhs(self):
        x = self.r.random()
        if x < .35 or self.depth > 2: return self.read()
        self.depth += 1
        cond = self.cond()
        body = " ".join(self.stmt() for _ in range(self.r.randrange(1, 4)))
        other = " ".join(self.stmt() for _ in range(self.r.randrange(0, 2)))
        self.depth -= 1
        return f"if {cond} {{ {body} {self.read()} }} else {{ {other} {self.read()} }}"
    def cond(self):
        i, j = self.idx(), self.idx(); v = self.vec()
        return self.c(f"{i} < {v}.len()", f"{i} < {j}", f"{i} != {j}", f"{i} == {j}", "c", "!c", f"{v}.len() > 0", f"{v}.len() == 2", f"{self.read()} > 3")
    def block(self, lo=1, hi=3):
        self.depth += 1
        keep = list(self.binds)
        out = " ".join(self.stmt() for _ in range(self.r.randrange(lo, hi)))
        self.binds = keep; self.depth -= 1
        return "{ " + out + " }"
    def stmt(self):
        if self.depth > 3: return f"{self.arr()}[{self.r.randrange(3)}] = {self.r.randrange(9)};"
        k = self.r.randrange(27); i, j = self.idx(), self.idx()
        if k < 4: v = self.vec(); return f"if {i} < {v}.len() {{ {v}[{i}] = {self.store(v)}; }}"
        if k == 4: v = self.vec(); return f"if {i} < {v}.len() {{ {v}[{i}] ^= {self.store(v)}; }}"
        if k == 5: a = self.arr(); return f"if {i} < {a}.len() {{ {a}[{i}] = {self.rhs()}; }}"
        if k == 6: v = self.loose(); return self.c(f"{v} = empty();", f"cut(&mut {v});")
        if k == 7: t = self.fresh(); v = self.loose(); return f"let mut {t}: Vec<u64> = mem_replace(&mut {v}, empty()); if {i} < {t}.len() {{ {t}[{i}] = {self.rhs()}; }} {self.loose()} = {t};"
        if k == 8: v = self.loose(); t = self.fresh(); return f"if {i} < {v}.len() {{ let {t}: u64 = vec_remove(&mut {v}, {i}); {self.stmt()} }}"
        if k == 9: v = self.loose(); t = self.fresh(); return f"if 0 < {v}.len() {{ let {t} = vec_remove(&mut {v}, 0); }}"
        if k in (10, 11, 12):
            o = "s.y" if k == 12 else self.opt(); x = self.fresh("x"); self.binds.append(x + ".n"); body = self.block(); some = self.c(f"{x}.n = {self.rhs()};", "", f"bump(&mut {x}.n, &a[0]);", f"set(&mut {x}, a[2]);", f"a[0] = peek(&{x});"); self.binds.remove(x + ".n")
            m = f"match {o if k == 12 else o + '[' + i + ']'} {{ Some({x}) => {{ {body[1:-1]} {some} }}, None => {{ {self.stmt()} }} }}"
            return m if k == 12 else f"if {i} < {o}.len() {{ {m} }}"
        if k == 13: o = self.opt(); return f"if {i} < {o}.len() {{ {o}[{i}] = {self.c('None', 'Some(Word { n: '+self.read()+' })')}; }}"
        if k == 14: o = self.opt(); return f"if {i} < {o}.len() {{ {self.c(f'clear(&mut {o}[{i}]);', f'fill(&mut {o}[{i}], a[1]);')} }}"
        if k == 15: return self.c("wipe(&mut o);", f"if {i} <= {j} && {j} <= o.len() {{ wipe(&mut o[{i}..{j}]); }}", f"s.y = {self.c('None','Some(Word { n: 4 })')};", "clear(&mut s.y);")
        if k == 16: v = self.vec(); return f"if {i} < {v}.len() && {j} < {v}.len() && {i} {self.c('!=','<','>')} {j} {{ bump(&mut {v}[{i}], &{v}[{j}]); }}"
        if k == 17: v = self.vec(); return f"if {i} <= {j} && {j} <= {v}.len() {{ both(&mut {v}[0..{i}], &mut {v}[{j}..{v}.len()]); }}"
        if k == 18: v = self.vec(); return f"if {i} <= {v}.len() {{ both(&mut {v}[{i}..{v}.len()], &mut {self.arr()}); }}"
        if k == 19:
            t = self.fresh("n"); self.loops += 1; ex = self.c("", f"if {self.cond()} {{ break; }}", f"if {self.cond()} {{ {t} += 1; continue; }}"); b = self.block(); self.loops -= 1
            return f"let mut {t}: usize = 0; while {t} < 3 decreases 3 - ({t} as int) {{ {b[1:-1]} {ex} {t} += 1; }}"
        if k == 20:
            v = self.vec(); t = self.fresh("n"); self.loops += 1; b = self.block(); self.loops -= 1
            return f"for {t} in 0..{v}.len() {{ if {t} < {v}.len() {{ {v}[{t}] = {self.store(v)}; }} {b[1:-1]} }}"
        if k == 21: return f"if {self.cond()} {self.block()} else {self.block()}"
        if k == 22:
            x, y, z, w = (self.fresh("x") for _ in range(4)); self.binds.append(x); b1 = self.block(); self.binds.remove(x)
            self.vecs.append(y); b2 = self.block(); self.vecs.remove(y); self.vecs.append(w); self.binds.append(z + ".n"); b3 = self.block(); self.vecs.remove(w); self.binds.remove(z + ".n")
            return f"match e {{ Shape::One({x}) => {b1}, Shape::Many({y}) => {b2}, Shape::Two({z}, {w}) => {b3}, Shape::Nil => {{ {self.stmt()} }} }}"
        if k == 23: return self.c("e = Shape::Nil;", "e = Shape::One(3);", "e = Shape::Many(empty());", "e = Shape::Two(Word { n: 1 }, empty());", f"change(&mut e, {self.r.randrange(6)});")
        if k == 24: v = self.vec(); self.frozen.append(v); w = self.loose(); self.frozen.pop(); return f"if {i} < {v}.len() {{ {v}[{i}] = cut_all(&mut {w}, {j}); }}"
        if k == 25: v = self.loose(); w = self.fresh("w"); return f"let mut {w}: Vec<u64> = mem_replace(&mut {v}, empty()); if {i} < {w}.len() {{ {w}[{i}] = {self.rhs()}; }} {v} = {w};"
        return f"if {self.cond()} {{ return {self.read()}; }}" if self.loops == 0 and self.r.random() < .4 else f"assert {self.claim()};"
    def claim(self):
        keep, self.vecs = self.vecs, []; v = self.vec(); self.vecs = keep; i, j = self.idx(), self.idx()
        return self.c(f"{v}.len() >= 0", f"{i} < {v}.len() ==> {i} <= {v}.len()", f"{i} < {v}.len() ==> {v}[{i}] == {self.r.randrange(9)}", f"{v}.len() == {self.r.randrange(3)}", f"a[{self.r.randrange(4)}] == {self.r.randrange(9)}", f"{i} < {j}")
    def program(self):
        code = "\n    ".join(self.stmt() for _ in range(self.r.randrange(1, 3)))
        return HELPERS + f'''
fn act(v: &mut Vec<u64>, u0: Vec<u64>, s0: Pair, m: &mut Vec<Option<Word>>, e: &mut Shape, i: usize, j: usize, k: usize, c: bool) -> u64
{{
    let mut u: Vec<u64> = u0;
    let mut s: Pair = s0;
    let mut a_: Vec<u64> = empty();
    let mut a: [u64; 4] = [1, 2, 3, 4];
    let mut o: [Option<Word>; 3] = [Some(Word {{ n: 7 }}), None, Some(Word {{ n: 8 }})];
    {code}
    {self.read()} ^ {self.read()}
}}

fn make(n: usize, x: u64) -> Vec<u64> uses alloc
{{
    let mut v: Vec<u64> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, n);
    let mut i: usize = 0;
    while i < n decreases n - i {{
        if v.len() < vec_capacity(&v) {{ vec_push(&mut v, x); }}
        i += 1;
    }}
    v
}}

fn options(n: usize) -> Vec<Option<Word>> uses alloc
{{
    let mut v: Vec<Option<Word>> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, n);
    let mut i: usize = 0;
    while i < n decreases n - i {{
        if v.len() < vec_capacity(&v) {{ vec_push(&mut v, if i == 1 {{ None }} else {{ Some(Word {{ n: 6 }}) }}); }}
        i += 1;
    }}
    v
}}

fn run(i: usize, j: usize, k: usize, c: bool, n: usize, p: usize, q: usize, t: u64) -> u64 uses alloc
{{
    let mut v: Vec<u64> = make(n, 7);
    let mut m: Vec<Option<Word>> = options(p);
    let s: Pair = Pair {{ x: make(q, 4), y: if c {{ Some(Word {{ n: 2 }}) }} else {{ None }}, z: [5, 6, 7] }};
    let mut e: Shape = if t == 0 {{ Shape::One(1) }} else if t == 1 {{ Shape::Many(make(p, 9)) }} else if t == 2 {{ Shape::Two(Word {{ n: 8 }}, make(p, 2)) }} else {{ Shape::Nil }};
    let r: u64 = act(&mut v, make(p, 3), s, &mut m, &mut e, i, j, k, c);
    let mut h: u64 = r ^ (v.len() as u64);
    for x in 0..v.len() {{ h ^= v[x]; }}
    h
}}

fn cases(i: usize, j: usize, k: usize) uses alloc, io
{{
    let mut h: u64 = 0;
    for n in 0usize..4 {{
        for t in 0usize..4 {{
            h ^= run(i, j, k, true, n, 1, 2, t as u64);
            h ^= run(i, j, k, false, n, 2, 1, t as u64);
            h ^= run(i, j, k, n == 1, 3, n, n, t as u64);
        }}
    }}
    print_uint(h);
    println();
}}

fn main() uses alloc, io
{{
    for i in 0usize..3 {{
        for j in 0usize..3 {{
            for k in 0usize..3 {{ cases(i, j, k); }}
        }}
    }}
}}
'''

if __name__ == "__main__":
    import sys
    print(Gen(int(sys.argv[1])).program())
