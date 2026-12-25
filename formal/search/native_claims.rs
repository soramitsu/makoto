//! Compare the emitted C with the reference interpreter, one function call at a time.
//!
//! `native.py` builds and runs this program. For every function on values of its own it makes
//! inputs, runs the interpreter, and calls the same function in three C programs: checked,
//! release and library release. Each is compiled with full optimization and again with the
//! address and undefined behavior sanitizers. The returned value, every `&mut` argument
//! and, in the checked program, the reported fault must agree. A release program is only
//! compared on calls that return and meet their contracts, because a proof rules out the rest.
//!
//! A `Box` or `Vec` argument is built on the C heap. After a call the driver frees what the
//! caller still owns, and no allocation may be left. A vector's capacity is compared too.
//!
//!     native_claims --work DIR [--mutations N] [--cases N] [--seed N] [--plant OLD NEW] FILE...
//!
//! A FILE is one Makoto module or a Core program in JSON. The output has one JSON line for
//! each program. `--plant` replaces text in the emitted C.
use makoto_cgen::{emit_c_for_target, emit_library, target::Target, Mode};
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty, TypeDef, TypeId};
use makoto_interp::{FaultClass, Interpreter, Limits, Outcome, Run, Value};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

struct R(u64);
impl R {
    fn next(&mut self) -> u64 {
        // SplitMix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize { (self.next() % n.max(1) as u64) as usize }
    fn chance(&mut self, percent: usize) -> bool { self.below(100) < percent }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T { xs[self.below(xs.len())] }
}

const LENGTHS: &[usize] = &[0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 20, 31, 32, 33, 47, 63, 64, 65, 80, 100, 127, 128, 129, 191, 200, 255, 256, 257, 300, 520];

/// `near` has the slice lengths, `model` the last elements, and `window` the limits that the
/// next index arguments take. `spine` is the depth that one path of a recursive value goes on to.
struct Input<'p> { p: &'p Program, r: R, near: Vec<i128>, len: usize, model: Vec<i128>, window: Vec<i128>, depth: usize, spine: usize }

/// Below this many pointers a recursive value ends as soon as its type allows.
const DEPTH: usize = 5;

/// How many boxes the smallest value of a type needs, or a large number after `fuel` steps.
fn height(p: &Program, ty: &Ty, fuel: usize) -> usize {
    if fuel == 0 { return 1000; }
    match ty.base(p) {
        Ty::Box(e) => 1 + height(p, e, fuel - 1),
        Ty::Array(e, n) if *n > 0 => height(p, e, fuel - 1),
        Ty::Struct(id) => match &p.types[id.index()] { TypeDef::Struct(d) => d.fields.iter().map(|f| height(p, &f.ty, fuel - 1)).max().unwrap_or(0), _ => 0 },
        Ty::Enum(id) => match &p.types[id.index()] { TypeDef::Enum(d) => (0..d.variants.len()).map(|k| variant(p, d.payload(k as u32), fuel - 1)).min().unwrap_or(0), _ => 0 },
        _ => 0,
    }
}
fn variant(p: &Program, tys: &[Ty], fuel: usize) -> usize { tys.iter().map(|t| height(p, t, fuel)).max().unwrap_or(0) }

impl Input<'_> {
    fn int(&mut self, t: IntTy) -> Value {
        if t == IntTy::U128 {
            let v = match self.r.below(5) {
                0 => BigInt::from(self.r.below(20)),
                1 => (BigInt::from(1) << 128) - 1 - self.r.below(3),
                2 => BigInt::from(1) << self.r.below(128),
                _ => (BigInt::from(self.r.next()) << 64) + self.r.next(),
            };
            return match i128::try_from(&v) { Ok(x) => Value::Int(x, t), Err(_) => Value::Big(Box::new(v), t) };
        }
        if t.bits() == 64 && !t.signed() && !self.window.is_empty() { return Value::Int(self.window.remove(0), t); }
        // A searched value is one that a slice has.
        if t.bits() < 64 && !self.model.is_empty() && self.r.chance(40) {
            let k = self.r.below(self.model.len());
            return Value::Int(t.wrap(self.model[k]), t);
        }
        let wide = (i128::from(self.r.next()) << 64) ^ i128::from(self.r.next());
        let v = match self.r.below(12) {
            0..=3 if !self.near.is_empty() => { let k = self.r.below(self.near.len()); self.near[k] + self.r.pick(&[0, 0, 0, 1, -1, 2, -2, 8, -8]) }
            0 | 1 => self.r.below(18) as i128,
            2 => t.max() - self.r.below(3) as i128,
            3 => t.min() + self.r.below(3) as i128,
            4 => (1i128 << self.r.below(t.bits() as usize - 1)) - self.r.below(3) as i128 + 1,
            5 | 6 => self.r.below(12) as i128,
            7 => -(self.r.below(5) as i128),
            8 => self.r.below(300) as i128,
            _ => wide,
        };
        Value::Int(t.wrap(v), t)
    }
    /// Elements of an array or slice in one of several styles.
    fn elements(&mut self, ty: &Ty, n: usize) -> Vec<Value> {
        let base = ty.base(self.p).clone();
        let Ty::Int(t) = base else { return (0..n).map(|_| self.value(ty)).collect() };
        if t.is_wide() { return (0..n).map(|_| self.int(t)).collect(); }
        let style = if !self.model.is_empty() && self.r.chance(30) { 7 } else { self.r.below(9) };
        let v: Vec<i128> = match style {
            0 => { let c = if self.r.chance(50) { 0 } else { t.wrap(i128::from(self.r.next())) }; vec![c; n] }
            1 | 2 => {
                let (c, d) = (self.r.pick(&[0, 1, 32, 48, 65, 97, 127, 128, 255]), self.r.pick(&[0, 1, 9, 10, 34, 92, 47, 128, 200, 255]));
                let mut v = vec![c; n];
                for _ in 0..self.r.below(3) { if n > 0 { let k = self.r.below(n); v[k] = d; } }
                v
            }
            3 => (0..n).map(|_| 32 + self.r.below(95) as i128).collect(),
            4 => {
                let mut b = Vec::new();
                while b.len() < n {
                    let c = self.r.pick(&['a', ' ', '0', '"', '\\', '\n', '\0', '\u{7f}', '\u{80}', '\u{7ff}', '\u{800}', '\u{d7ff}', '\u{e000}', '\u{ffff}', '\u{10000}', '\u{10ffff}']);
                    let mut s = [0; 4];
                    if b.len() + c.len_utf8() > n { b.push(b'z'); continue; }
                    b.extend_from_slice(c.encode_utf8(&mut s).as_bytes());
                }
                if n > 0 && self.r.chance(40) { let k = self.r.below(n); b[k] = self.r.next() as u8; }
                b.into_iter().map(i128::from).collect()
            }
            5 => (0..n).map(|_| self.r.below(4) as i128).collect(),
            6 => (0..n as i128).collect(),
            7 if !self.model.is_empty() => {
                let k = self.r.below(self.model.len());
                let mut v: Vec<i128> = (0..n).map(|i| self.model[if self.r.0 % 2 == 0 { i } else { i + k } % self.model.len()]).collect();
                if n > 0 && self.r.chance(60) { let k = self.r.below(n); v[k] ^= 1 << self.r.below(8); }
                v
            }
            _ => (0..n).map(|_| i128::from(self.r.next())).collect(),
        };
        let v: Vec<i128> = v.into_iter().map(|x| t.wrap(x)).collect();
        self.model = v.clone();
        v.into_iter().map(|x| Value::Int(x, t)).collect()
    }
    fn value(&mut self, ty: &Ty) -> Value {
        match ty {
            Ty::Unit => Value::Unit,
            Ty::Bool => Value::Bool(self.r.chance(50)),
            Ty::Int(t) => self.int(*t),
            Ty::Array(e, n) => Value::Array(self.elements(e, *n as usize)),
            Ty::Slice(e) => {
                if !self.r.chance(60) {
                    // The largest one makes the bulk maps use several threads.
                    self.len = if self.r.chance(2) { 4500 } else { self.r.pick(LENGTHS) };
                }
                let n = if heap(self.p, e) { self.r.below(5) } else { self.len };
                self.near.push(n as i128);
                Value::Array(self.elements(e, n))
            }
            Ty::Option(e) if self.depth >= DEPTH => {
                let on = self.depth < self.spine && niche(self.p, e) && self.r.chance(98);
                let v = on.then(|| Box::new(self.value(e)));
                if on { self.spine = 0; }
                Value::Option(v)
            }
            Ty::Option(e) => Value::Option(self.r.chance(65).then(|| Box::new(self.value(e)))),
            Ty::Box(e) => {
                self.depth += 1;
                let v = self.value(e);
                self.depth -= 1;
                Value::Box(Box::new(v))
            }
            Ty::Vec(e) => {
                let n = if self.depth >= DEPTH { 0 }
                    else if self.depth > 0 || heap(self.p, e) { self.r.below(4) }
                    else if self.r.chance(50) { self.r.below(5) }
                    else if self.r.chance(50) { self.len.min(520) }
                    else { self.r.pick(LENGTHS) };
                if self.depth == 0 { self.near.push(n as i128); }
                self.depth += 1;
                let xs = self.elements(e, n);
                self.depth -= 1;
                Value::Vec(xs, (n + self.r.pick(&[0, 0, 1, 3, n])) as u64)
            }
            Ty::Refined(id) => match &self.p.types[id.index()] { TypeDef::Refine(d) => self.value(&d.base.clone()), _ => unreachable!() },
            Ty::Struct(id) => match &self.p.types[id.index()] {
                TypeDef::Struct(d) => {
                    // The limits are for arguments. An index inside a record is often zero.
                    let window = std::mem::take(&mut self.window);
                    let zero = !window.is_empty() && self.r.chance(50);
                    let fields = d.fields.iter().map(|f| match f.ty { Ty::Int(t) if zero => Value::Int(0, t), _ => self.value(&f.ty) }).collect();
                    self.window = window;
                    Value::Struct(*id, fields)
                }
                _ => unreachable!(),
            },
            Ty::Enum(id) => match &self.p.types[id.index()] {
                TypeDef::Enum(d) => {
                    let k = if self.depth < DEPTH { self.r.below(d.variants.len()) } else { (0..d.variants.len()).min_by_key(|k| variant(self.p, d.payload(*k as u32), 20)).unwrap() };
                    // The interpreter has one form for a variant without a payload.
                    let tys = d.payload(k as u32).to_vec();
                    if !tys.is_empty() {
                        Value::Variant(*id, k as u32, tys.iter().map(|t| self.value(t)).collect())
                    } else { Value::Enum(*id, k as u32) }
                }
                _ => unreachable!(),
            },
            _ => unreachable!("filtered type"),
        }
    }
}

/// Types this driver can build and print: no shared, task or specification type. A recursive
/// type passes when its other parts do.
fn plain(p: &Program, ty: &Ty, seen: &mut BTreeSet<TypeId>) -> bool {
    match ty {
        Ty::Unit | Ty::Bool | Ty::Int(_) => true,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Option(e) | Ty::Box(e) | Ty::Vec(e) => plain(p, e, seen),
        Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => !seen.insert(*id) || match &p.types[id.index()] {
            TypeDef::Struct(d) => d.fields.iter().all(|f| plain(p, &f.ty, seen)),
            TypeDef::Enum(d) => d.payloads.iter().flatten().all(|t| plain(p, t, seen)),
            TypeDef::Refine(d) => plain(p, &d.base, seen),
        },
        _ => false,
    }
}

/// Whether a value of the type owns storage on the heap.
fn heap(p: &Program, ty: &Ty) -> bool {
    match ty.base(p) {
        Ty::Box(_) | Ty::Vec(_) => true,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Option(e) => heap(p, e),
        Ty::Struct(id) => match &p.types[id.index()] { TypeDef::Struct(d) => d.fields.iter().any(|f| heap(p, &f.ty)), _ => false },
        Ty::Enum(id) => match &p.types[id.index()] { TypeDef::Enum(d) => d.payloads.iter().flatten().any(|t| heap(p, t)), _ => false },
        _ => false,
    }
}

/// An optional box is one pointer.
fn niche(p: &Program, ty: &Ty) -> bool { matches!(ty.base(p), Ty::Box(_)) }

fn cname(p: &Program, ty: &Ty) -> String {
    match ty {
        Ty::Unit => "mk_unit".into(),
        Ty::Bool => "uint8_t".into(),
        Ty::Int(t) if t.is_wide() => "mk_u128".into(),
        Ty::Int(t) => format!("uint{}_t", t.bits()),
        Ty::Refined(_) => cname(p, ty.base(p)),
        Ty::Struct(id) => format!("mk_s{}", id.0),
        Ty::Enum(id) => format!("mk_e{}", id.0),
        Ty::Array(e, n) => format!("mk_a{n}_{}", cname(p, e)),
        Ty::Slice(e) => format!("mk_slice_{}", cname(p, e)),
        Ty::Option(e) if niche(p, e) => cname(p, e),
        Ty::Option(e) => format!("mk_opt_{}", cname(p, e)),
        Ty::Box(e) => format!("mk_box_{}", cname(p, e)),
        Ty::Vec(e) => format!("mk_vec_{}", cname(p, e)),
        _ => unreachable!(),
    }
}

fn bits(v: &Value) -> u128 {
    match v {
        Value::Int(x, t) => { let u = *x as u128; if t.bits() == 128 { u } else { u & ((1u128 << t.bits()) - 1) } }
        Value::Big(x, _) => u128::try_from(&**x).unwrap(),
        _ => unreachable!(),
    }
}

/// A C initializer of a value. One that owns storage allocates it, so it belongs in a function.
fn init(p: &Program, ty: &Ty, v: &Value, out: &mut String) {
    match (ty.base(p), v) {
        (_, Value::Unit) => out.push_str("{0}"),
        (_, Value::Bool(b)) => out.push_str(if *b { "1" } else { "0" }),
        (Ty::Int(t), _) => {
            let x = bits(v);
            if t.is_wide() { write!(out, "((mk_u128)UINT64_C({}) << 64 | UINT64_C({}))", x >> 64, x as u64).unwrap() } else { write!(out, "{x}U{}", if x >> 32 != 0 { "LL" } else { "" }).unwrap() }
        }
        (Ty::Array(e, n), Value::Array(xs)) => {
            if *n == 0 { return out.push_str("{0}"); }
            out.push_str("{ .data = {");
            for x in xs { init(p, e, x, out); out.push(','); }
            out.push_str("} }");
        }
        (Ty::Box(e), Value::Box(x)) => {
            let t = cname(p, e);
            write!(out, "({{ {t} *q = malloc(sizeof({t})); *q = ({t})").unwrap();
            init(p, e, x, out);
            out.push_str("; q; })");
        }
        (Ty::Vec(e), Value::Vec(xs, cap)) => {
            if *cap == 0 { return out.push_str("{0}"); }
            let t = cname(p, e);
            write!(out, "{{ .ptr = ({{ {t} *q = malloc({cap} * sizeof({t}));").unwrap();
            fill(p, e, xs, "q", out);
            write!(out, " q; }}), .len = {}, .cap = {cap} }}", xs.len()).unwrap();
        }
        (Ty::Option(e), Value::Option(x)) if niche(p, e) => match x { None => out.push('0'), Some(x) => init(p, e, x, out) },
        (Ty::Option(e), Value::Option(x)) => match x {
            None => out.push_str("{0}"),
            Some(x) => { out.push_str("{ .tag = 1, .value = "); init(p, e, x, out); out.push_str(" }"); }
        },
        (Ty::Struct(id), Value::Struct(_, xs)) => {
            let TypeDef::Struct(d) = &p.types[id.index()] else { unreachable!() };
            if xs.is_empty() { return out.push_str("{0}"); }
            out.push('{');
            for (f, x) in d.fields.iter().zip(xs) { init(p, &f.ty, x, out); out.push(','); }
            out.push('}');
        }
        (_, Value::Enum(_, k)) => write!(out, "{{ .tag = {k} }}").unwrap(),
        (Ty::Enum(id), Value::Variant(_, k, xs)) => {
            let TypeDef::Enum(d) = &p.types[id.index()] else { unreachable!() };
            write!(out, "{{ .tag = {k}").unwrap();
            if !xs.is_empty() {
                write!(out, ", .u = {{ .v{k} = {{").unwrap();
                for (t, x) in d.payloads[*k as usize].iter().zip(xs) { init(p, t, x, out); out.push(','); }
                out.push_str("} }");
            }
            out.push_str(" }");
        }
        (t, v) => unreachable!("{t:?} {v:?}"),
    }
}

/// Statements that store the elements at `to`.
fn fill(p: &Program, e: &Ty, xs: &[Value], to: &str, out: &mut String) {
    let t = cname(p, e);
    if heap(p, e) {
        for (i, x) in xs.iter().enumerate() { write!(out, " {to}[{i}] = ({t})").unwrap(); init(p, e, x, out); out.push(';'); }
    } else if !xs.is_empty() {
        write!(out, " static const {t} d[] = {{").unwrap();
        for x in xs { init(p, e, x, out); out.push(','); }
        write!(out, "}}; memcpy({to}, d, sizeof d);").unwrap();
    }
}

/// The text both sides print for a value.
fn show(v: &Value, out: &mut String) {
    match v {
        Value::Unit => out.push('u'),
        Value::Bool(b) => write!(out, "{:x},", u8::from(*b)).unwrap(),
        Value::Int(..) | Value::Big(..) => write!(out, "{:x},", bits(v)).unwrap(),
        Value::Array(xs) | Value::Struct(_, xs) => { out.push('('); for x in xs { show(x, out) } out.push(')'); }
        Value::Vec(xs, cap) => { out.push('['); for x in xs { show(x, out) } write!(out, "]{cap},").unwrap(); }
        Value::Box(x) => { out.push('*'); show(x, out) }
        Value::Option(None) => out.push('N'),
        Value::Option(Some(x)) => { out.push('S'); show(x, out) }
        Value::Enum(_, k) => write!(out, "#{k}").unwrap(),
        Value::Variant(_, k, xs) => { write!(out, "#{k}").unwrap(); for x in xs { show(x, out) } }
        _ => unreachable!(),
    }
}

/// C functions which print each type in the same form, and others which free what a value owns.
#[derive(Default)]
struct Helpers { names: BTreeMap<String, usize>, declared: String, text: String }
impl Helpers {
    fn get(&mut self, p: &Program, ty: &Ty) -> usize {
        let key = format!("{:?}", ty);
        if let Some(k) = self.names.get(&key) { return *k; }
        // A recursive type finds its own number.
        let k = self.names.len();
        self.names.insert(key, k);
        let base = ty.base(p).clone();
        let c = cname(p, &base);
        let mut free = String::new();
        let body = match &base {
            Ty::Unit => "putchar('u');".to_owned(),
            Ty::Bool => "printf(\"%x,\", (unsigned)*v);".to_owned(),
            Ty::Int(t) if t.is_wide() => "if (*v >> 64) printf(\"%\" PRIx64 \"%016\" PRIx64 \",\", (uint64_t)(*v >> 64), (uint64_t)*v); else printf(\"%\" PRIx64 \",\", (uint64_t)*v);".to_owned(),
            Ty::Int(_) => "printf(\"%\" PRIx64 \",\", (uint64_t)*v);".to_owned(),
            Ty::Array(_, 0) => "printf(\"()\");".to_owned(),
            Ty::Array(e, n) => {
                let k = self.get(p, e);
                write!(free, "for (int i = 0; i < {n}; ++i) cd_d{k}(&v->data[i]);").unwrap();
                format!("putchar('('); for (int i = 0; i < {n}; ++i) cd_p{k}(&v->data[i]); putchar(')');")
            }
            Ty::Slice(e) => {
                let k = self.get(p, e);
                write!(free, "for (uint64_t i = 0; i < v->len; ++i) cd_d{k}(&v->data[i]); free(v->data);").unwrap();
                format!("putchar('('); for (uint64_t i = 0; i < v->len; ++i) cd_p{k}(&v->data[i]); putchar(')');")
            }
            Ty::Vec(e) => {
                let k = self.get(p, e);
                write!(free, "for (uint64_t i = 0; i < v->len; ++i) cd_d{k}(&v->ptr[i]); if (v->cap) free(v->ptr);").unwrap();
                format!("putchar('['); for (uint64_t i = 0; i < v->len; ++i) cd_p{k}(&v->ptr[i]); printf(\"]%\" PRIu64 \",\", v->cap);")
            }
            Ty::Box(e) => { let k = self.get(p, e); write!(free, "cd_d{k}(*v); free(*v);").unwrap(); format!("putchar('*'); cd_p{k}(*v);") }
            Ty::Option(e) if niche(p, e) => { let k = self.get(p, e); write!(free, "if (*v) cd_d{k}(v);").unwrap(); format!("if (*v) {{ putchar('S'); cd_p{k}(v); }} else putchar('N');") }
            Ty::Option(e) => {
                let k = self.get(p, e);
                write!(free, "if (v->tag) cd_d{k}(&v->value);").unwrap();
                format!("if (v->tag) {{ if (v->tag != 1) printf(\"tag%d\", v->tag); putchar('S'); cd_p{k}(&v->value); }} else putchar('N');")
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(d) = &p.types[id.index()] else { unreachable!() };
                let mut s = "putchar('(');".to_owned();
                for (i, f) in d.fields.iter().enumerate() {
                    let k = self.get(p, &f.ty);
                    write!(s, " cd_p{k}(&v->f{i});").unwrap();
                    write!(free, " cd_d{k}(&v->f{i});").unwrap();
                }
                s + " putchar(')');"
            }
            Ty::Enum(id) => {
                let TypeDef::Enum(d) = &p.types[id.index()] else { unreachable!() };
                let mut s = "printf(\"#%u\", v->tag);".to_owned();
                for (a, tys) in d.payloads.iter().enumerate() {
                    if tys.is_empty() { continue; }
                    for (out, call) in [(&mut s, "p"), (&mut free, "d")] { write!(out, " if (v->tag == {a}) {{").unwrap(); for (i, t) in tys.iter().enumerate() { let k = self.get(p, t); write!(out, " cd_{call}{k}(&v->u.v{a}.f{i});").unwrap(); } out.push('}'); }
                }
                s
            }
            _ => unreachable!(),
        };
        if !heap(p, &base) { free.clear(); }
        writeln!(self.declared, "static void cd_p{k}(const {c} *v); static void cd_d{k}({c} *v);").unwrap();
        writeln!(self.text, "CD_CALLER void cd_p{k}(const {c} *v) {{ (void)v; {body} }}\nCD_CALLER void cd_d{k}({c} *v) {{ (void)v; {free} }}").unwrap();
        k
    }
}

struct Case { args: Vec<Value>, expected: String, contracts: bool, fault: bool, shared: Option<(usize, usize, usize)> }

struct Report { functions: usize, owning: usize, returned: usize, faults: usize, limited: usize, different: Vec<String>, rewrites: BTreeMap<&'static str, usize>, planted: usize, not_run: Vec<String> }

const REWRITES: &[(&str, &str)] = &[
    ("grouped sum", "partial_sum"), ("grouped count", "matches +="), ("whole-slice order", "memcmp(a, b,"), ("grouped comparison", "uint64_t different = 0;"),
    ("grouped search", "0x0101010101010101"), ("shared table", "mk_table"), ("bulk map", "&& mk_bulk_"), ("CRC-64", ") return mk_crc64_xz("), ("CRC-16", "return mk_crc16_ccitt("),
    ("UTF-8", "|| mk_utf8_valid("), ("SHA-256 block", "    mk_sha256_block(v"), ("SHA-256 words", "    mk_sha256_compress_words(v"), ("SHA-256 prefix", "mk_sha256_try_prefix(v"),
    ("carried copy", "mk_hold_copy("), ("predicate reuse", "mk_reuse_fn"), ("projected call", "mk_project_fn"), ("inlined", "always_inline"), ("tree fold", "Explicit continuation stack"),
    ("vector loop pragma", "#pragma clang loop"),
];

fn location(p: &Program, f: &makoto_interp::Fault) -> String {
    let s = f.span;
    if s.is_dummy() { format!("{} <generated>", f.id()) } else { format!("{} {}:{}..{}", f.id(), p.files[s.file.0 as usize], s.lo, s.hi) }
}

fn text(p: &Program, f: &makoto_core::Func, run: &Run) -> Option<(String, bool)> {
    let mut out = String::new();
    match &run.outcome {
        Outcome::Returned(v) => {
            show(v, &mut out);
            let modes = f.params.iter().filter(|x| x.mode != ParamMode::Ghost);
            for (prm, referent) in modes.zip(&run.referents) {
                if prm.mode == ParamMode::RefMut { out.push('|'); show(referent.as_ref()?, &mut out); }
            }
            Some((out, false))
        }
        Outcome::Fault(x) => {
            let code = match x.class { FaultClass::Bounds => 101, FaultClass::Overflow => 102, FaultClass::DivZero => 103, FaultClass::Shift => 104, FaultClass::Unreachable => 105, FaultClass::Variant => 106 };
            Some((format!("{}\n!{code}", location(p, x)), true))
        }
        _ => None,
    }
}

/// Compile all modes into one executable and return the output of each. A run that stops
/// early leaves the later modes without output.
fn compile(dir: &Path, kind: &str, sources: &[(&str, String)], flags: &[&str]) -> Result<Vec<String>, String> {
    let mut cc = Command::new("/usr/bin/clang");
    cc.args(["-std=c11", "-fwrapv", "-fno-strict-aliasing", "-w", "-D_FORTIFY_SOURCE=0", "-fbracket-depth=4096"]).args(flags).arg("-o").arg(dir.join(kind));
    let (mut main, mut calls) = ("#include <stdio.h>\n".to_owned(), String::new());
    for (mode, source) in sources {
        let file = dir.join(format!("{mode}.c"));
        std::fs::write(&file, source.replace("CD_RUN", &format!("cd_run_{mode}"))).unwrap();
        cc.arg(file);
        write!(main, "void cd_run_{mode}(void);\n").unwrap();
        write!(calls, "    puts(\"@@{mode}\"); cd_run_{mode}();\n").unwrap();
    }
    let file = dir.join("main.c");
    std::fs::write(&file, format!("{main}int main(void) {{\n{calls}    return 0;\n}}\n")).unwrap();
    let out = cc.arg(file).output().unwrap();
    if !out.status.success() { return Err(format!("clang: {}", String::from_utf8_lossy(&out.stderr).chars().take(600).collect::<String>())); }
    let run = Command::new(dir.join(kind)).env("UBSAN_OPTIONS", "halt_on_error=1").env("ASAN_OPTIONS", "halt_on_error=1:detect_stack_use_after_return=1").output().unwrap();
    let mut out = String::from_utf8_lossy(&run.stdout).into_owned();
    if !run.status.success() {
        let marks = ["error", "ERROR", "#0 ", "#1 ", "#2 "];
        write!(out, "\n@stopped {:?}: {}\n", run.status, String::from_utf8_lossy(&run.stderr).lines().filter(|l| marks.iter().any(|m| l.contains(m))).take(5).collect::<Vec<_>>().join(" / ")).unwrap();
    }
    let mut parts: Vec<String> = out.split("@@").skip(1).map(|s| s.split_once('\n').map_or(String::new(), |(_, b)| b.to_owned())).collect();
    parts.resize(sources.len(), String::new());
    Ok(parts)
}

fn driver(p: &Program, all: &BTreeMap<usize, Vec<Case>>, release: bool) -> (String, Vec<(usize, usize)>) {
    let (mut data, mut main, mut order, mut helpers) = (String::new(), String::new(), Vec::new(), Helpers::default());
    for (&f, cases) in all {
        let func = &p.fns[f];
        let params: Vec<_> = func.params.iter().filter(|x| x.mode != ParamMode::Ghost).map(|x| (x.mode, func.locals[x.local.index()].ty.clone())).collect();
        // The pointer keeps the function from being inlined again for every call.
        writeln!(data, "static __typeof__(&mk_fn{f}) volatile cd_f{f} = mk_fn{f};").unwrap();
        for (c, case) in cases.iter().enumerate() {
            if release && (case.fault || !case.contracts) { continue; }
            order.push((f, c));
            let n = order.len() - 1;
            let (mut args, mut post, mut pre) = (Vec::new(), String::new(), String::new());
            for (k, ((mode, ty), v)) in params.iter().zip(&case.args).enumerate() {
                let t = cname(p, ty);
                if let Ty::Slice(e) = ty.base(p) {
                    let Value::Array(xs) = v else { unreachable!() };
                    let et = cname(p, e);
                    if let Some((a, b, at)) = case.shared.filter(|s| s.1 == k) {
                        let _ = b;
                        write!(pre, " {t} a{k} = {{a{a}.data + {at}, {}}};", xs.len()).unwrap();
                    } else if heap(p, e) {
                        write!(pre, " {et} *m{k} = malloc({0} * sizeof({et})); {{", xs.len()).unwrap();
                        fill(p, e, xs, &format!("m{k}"), &mut pre);
                        write!(pre, " }} {t} a{k} = {{m{k}, {}}};", xs.len()).unwrap();
                        let d = helpers.get(p, ty);
                        write!(post, " cd_d{d}(&a{k});").unwrap();
                    } else {
                        if !xs.is_empty() {
                            write!(data, "static const {et} cd_{n}_{k}[] = {{").unwrap();
                            for x in xs { init(p, e, x, &mut data); data.push(','); }
                            data.push_str("};\n");
                        }
                        // Exactly sized storage lets the sanitizer see every access past the slice.
                        write!(pre, " {et} *m{k} = malloc({0} * sizeof({et})); {1} {t} a{k} = {{m{k}, {0}}};", xs.len(), if xs.is_empty() { String::new() } else { format!("memcpy(m{k}, cd_{n}_{k}, sizeof cd_{n}_{k});") }).unwrap();
                        write!(post, " free(m{k});").unwrap();
                    }
                } else {
                    let mut s = String::new();
                    init(p, ty, v, &mut s);
                    if heap(p, ty) {
                        write!(pre, " {t} *a{k} = malloc(sizeof *a{k}); *a{k} = ({t}){s};").unwrap();
                        // A value argument belongs to the called function.
                        if *mode != ParamMode::Value { let d = helpers.get(p, ty); write!(post, " cd_d{d}(a{k});").unwrap(); }
                    } else {
                        writeln!(data, "static const {t} cd_{n}_{k} = {s};").unwrap();
                        write!(pre, " {t} *a{k} = malloc(sizeof *a{k}); *a{k} = cd_{n}_{k};").unwrap();
                    }
                    write!(post, " free(a{k});").unwrap();
                }
                let slice = matches!(ty.base(p), Ty::Slice(_));
                args.push(format!("{}a{k}", match (mode, slice) { (ParamMode::Value, _) => "*", (_, true) => "&", _ => "" }));
            }
            let ret = cname(p, &func.ret);
            let rp = helpers.get(p, &func.ret);
            let mut shown = format!(" cd_p{rp}(&r);");
            for (k, (mode, ty)) in params.iter().enumerate() {
                if *mode == ParamMode::RefMut {
                    let q = helpers.get(p, ty);
                    let at = if matches!(ty.base(p), Ty::Slice(_)) { "&" } else { "" };
                    write!(shown, " putchar('|'); cd_p{q}({at}a{k});").unwrap();
                }
            }
            if heap(p, &func.ret) { write!(post, " cd_d{rp}(&r);").unwrap(); }
            write!(post, " if (cd_live) printf(\"leak%ld\", cd_live);").unwrap();
            let (enter, leave) = if case.fault { ("int cd_s = setjmp(cd_back); if (!cd_s) {", "} printf(\"!%d\", cd_s);") } else { ("", "") };
            writeln!(data, "CD_CALLER void cd_c{n}(void) {{ cd_live = 0; {enter}{pre} {ret} r = cd_f{f}({});{shown}{post} {leave} putchar('\\n'); fflush(stdout); }}", args.join(", ")).unwrap();
            writeln!(main, "    cd_c{n}();").unwrap();
        }
    }
    (format!("\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n/* Only the tested functions need optimization. */\n#define CD_CALLER static __attribute__((optnone, noinline))\n{}{}{data}__attribute__((optnone)) void CD_RUN(void) {{\n{main}}}\n", helpers.declared, helpers.text), order)
}

fn check(p: &Program, name: &str, seed: u64, count: usize, dir: &Path, plant: &[(String, String)]) -> Result<Report, String> {
    let mut report = Report { functions: 0, owning: 0, returned: 0, faults: 0, limited: 0, different: vec![], rewrites: BTreeMap::new(), planted: 0, not_run: vec![] };
    let limits = Limits { max_steps: 60_000, max_spec_steps: 20_000, ..Limits::default() };
    let interp = Interpreter::new(p).map_err(|e| format!("not well formed: {e}"))?.with_limits(limits);
    let mut all = BTreeMap::new();
    for (i, f) in p.fns.iter().enumerate() {
        let ok = f.intrinsic.is_none() && f.body.is_some() && f.effects.iter().all(|e| *e == makoto_core::Effect::Alloc)
            && f.params.iter().all(|x| x.mode == ParamMode::Ghost || plain(p, &f.locals[x.local.index()].ty, &mut BTreeSet::new()))
            && !f.params.iter().any(|x| x.mode == ParamMode::Ghost)
            && !f.params.is_empty() && plain(p, &f.ret, &mut BTreeSet::new());
        if !ok { continue; }
        let mut g = Input { p, r: R(seed ^ (i as u64) << 32), near: vec![], len: 0, model: vec![], window: vec![], depth: 0, spine: 0 };
        let tys: Vec<_> = f.params.iter().map(|x| (x.mode, f.locals[x.local.index()].ty.clone())).collect();
        let (mut inputs, mut shares) = (Vec::new(), Vec::new());
        for _ in 0..count {
            g.near = vec![0];
            // The explicit stack of a tree fold has 32 frames, and each further page 256.
            g.spine = if g.r.chance(12) { g.r.pick(&[31, 32, 33, 34, 60, 288, 289, 290]) } else { 0 };
            if g.spine > 0 { g.near.push(g.spine as i128); }
            g.model.clear();
            g.len = g.r.pick(LENGTHS);
            // Half of the calls take most of a slice, which the replaced loops need.
            let window = g.r.chance(50);
            if window && g.r.chance(60) { g.len += 129 }
            g.window.clear();
            // Slices first, so that indices can be drawn near their lengths.
            let mut args = vec![Value::Unit; tys.len()];
            let long = |ty: &Ty| matches!(ty.base(p), Ty::Slice(_) | Ty::Vec(_));
            for pass in 0..2 {
                if pass == 1 && window {
                    let len = *g.near.last().unwrap();
                    let start = g.r.pick(&[0, 0, 0, 1, 3, 8, 17]).min(len);
                    let end = (len - g.r.pick(&[0, 0, 0, 1, 2, 9])).max(start);
                    g.window = vec![start, end];
                }
                for (k, (_, ty)) in tys.iter().enumerate() {
                    if long(ty) == (pass == 0) { args[k] = g.value(ty); }
                }
            }
            // Two shared slices may view the same memory: let one be a part of the other.
            let views: Vec<_> = (0..tys.len()).filter(|k| tys[*k].0 == ParamMode::Ref && matches!(tys[*k].1.base(p), Ty::Slice(e) if !heap(p, e))).collect();
            let mut shared = None;
            if views.len() > 1 && g.r.chance(20) && tys[views[0]].1 == tys[views[1]].1 {
                let Value::Array(xs) = args[views[0]].clone() else { unreachable!() };
                let at = g.r.below(xs.len() + 1);
                let len = if g.r.chance(50) { xs.len() - at } else { g.r.below(xs.len() - at + 1) };
                args[views[1]] = Value::Array(xs[at..at + len].to_vec());
                shared = Some((views[0], views[1], at));
            }
            inputs.push((args, vec![]));
            shares.push(shared);
        }
        let runs = match interp.run_function_batch(FnId(i as u32), &inputs) { Ok(r) => r, Err(e) => { report.not_run.push(format!("{}: {e}", f.name)); continue; } };
        let mut cases = Vec::new();
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        for (((args, _), run), shared) in inputs.into_iter().zip(runs).zip(shares) {
            let entry = run.contracts_ok();
            match text(p, f, &run) {
                None => report.limited += 1,
                Some((expected, fault)) => {
                    if fault {
                        let k = seen.entry(expected.clone()).or_default();
                        *k += 1;
                        if *k > 3 { continue; }
                        report.faults += 1;
                    } else { report.returned += 1; }
                    cases.push(Case { args, expected, contracts: entry, fault, shared });
                }
            }
        }
        if !cases.is_empty() {
            report.functions += 1;
            report.owning += usize::from(heap(p, &f.ret) || tys.iter().any(|(_, t)| heap(p, t)));
            all.insert(i, cases);
        }
    }
    if all.is_empty() { return Ok(report); }
    let modules: BTreeSet<String> = p.fns.iter().filter(|f| f.public).map(|f| f.name.module.clone()).collect();
    let tune = if seed % 2 == 0 { Target::Portable } else { Target::Arm64 };
    let mut sources = vec![
        ("checked", emit_c_for_target(p, Mode::Checked, Target::Portable)),
        ("release", emit_c_for_target(p, Mode::Release, tune)),
    ];
    if !modules.is_empty() { sources.push(("library", emit_library(p, Mode::Release, &modules, false))); }
    let (mut texts, mut orders) = (Vec::new(), Vec::new());
    for (mode, source) in sources {
        let source = match source {
            Ok(s) => s,
            Err(_) if mode == "library" => continue,
            Err(e) => { return Err(format!("emission {mode}: {e:?}").chars().take(300).collect()); }
        };
        let own = source.split("int main(").next().unwrap();
        for (k, mark) in REWRITES { if own.contains(mark) { *report.rewrites.entry(k).or_default() += 1; } }
        let release = mode != "checked";
        let (tail, order) = driver(p, &all, release);
        let exit = "    (void)fwrite(message, 1, length, stderr);\n    exit(status);\n";
        if !release && !source.contains(exit) && source.contains("mk_checked_fault(") { return Err("the fault exit has another form".into()); }
        // A fault returns to the driver, so that one process can run every case.
        let mut source = "#include <setjmp.h>\n#include <stddef.h>\n#include <stdlib.h>\nstatic long cd_live;\nstatic void *cd_malloc(size_t n) { void *p = malloc(n); cd_live += p != 0; return p; }\nstatic void *cd_calloc(size_t n, size_t m) { void *p = calloc(n, m); cd_live += p != 0; return p; }\nstatic void *cd_realloc(void *q, size_t n) { void *p = realloc(q, n); cd_live += p && !q; return p; }\nstatic void cd_free(void *p) { cd_live -= p != 0; free(p); }\n#define malloc cd_malloc\n#define calloc cd_calloc\n#define realloc cd_realloc\n#define free cd_free\nstatic jmp_buf cd_back;\nstatic _Noreturn void cd_fault(const char *, size_t, int);\n".to_owned()
            + &source.replace("int main(", "static int cd_original_main(").replace(exit, "    cd_fault(message, length, status);\n")
            + "\nstatic _Noreturn void cd_fault(const char *m, size_t n, int s) { fwrite(m, 1, n, stdout); longjmp(cd_back, s); }\n" + &tail;
        for (old, new) in plant {
            if source.contains(old) { report.planted += 1; source = source.replace(old, new); }
        }
        texts.push((mode, source));
        orders.push(order);
    }
    for (kind, flags) in [("O3", &["-O3", "-fno-builtin"][..]), ("sanitized", &["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-g1"][..])] {
        if !plant.is_empty() && !report.different.is_empty() { break; }
        let parts = match compile(dir, kind, &texts, flags) { Ok(x) => x, Err(e) => { report.different.push(format!("{name} {kind}: {e}")); continue; } };
        'modes: for (((mode, _), order), got) in texts.iter().zip(&orders).zip(&parts) {
            // A faulting case prints two lines: the report and the exit status.
            let mut lines = got.lines();
            for (f, c) in order {
                let case = &all[f][*c];
                let mut line = lines.next().unwrap_or("@missing").to_owned();
                if case.fault { line = format!("{line}\n{}", lines.next().unwrap_or("@missing")); }
                if line != case.expected {
                    let cut = |s: &str| s.chars().take(160).collect::<String>();
                    let args = case.args.iter().map(|a| { let mut s = String::new(); show(a, &mut s); cut(&s) }).collect::<Vec<_>>().join(" ; ");
                    report.different.push(format!("{name} {} {mode} {kind}: C {} / interpreter {} / arguments {args}{}", p.fns[*f].name, cut(&line), cut(&case.expected), if case.shared.is_some() { " (shared)" } else { "" }));
                    if line.contains('@') || line.is_empty() { report.different.push(parts.concat().lines().last().unwrap_or("").chars().take(500).collect()); break 'modes; }
                }
            }
        }
    }
    Ok(report)
}

const CHANGES: &[(&str, &[&str])] = &[
    ("<=", &["<", ">=", "=="]), ("<", &["<=", ">", "!="]), (">=", &[">", "<="]), (">", &[">=", "<", "!="]), ("==", &["!=", "<="]), ("!=", &["==", "<"]), ("&&", &["||"]), ("||", &["&&"]),
    ("+%", &["-%", "^"]), ("-%", &["+%"]), ("+", &["-", "+%"]), ("-", &["+"]), ("*", &["+"]), ("^", &["&", "|"]), ("&", &["|", "^"]), ("|", &["&", "^"]), (">>", &["<<%"]), ("<<%", &[">>"]), ("+=", &["-="]), ("-=", &["+="]),
    ("true", &["false"]), ("false", &["true"]), ("0", &["1", "2"]), ("1", &["0", "2"]), ("2", &["1", "3"]), ("4", &["3", "8"]), ("8", &["7", "4"]), ("break", &["continue"]), ("continue", &["break"]), ("/", &["%"]), ("%", &["/"]),
];

/// The source with `n` tokens replaced: by a near relative, another name, or a near number.
fn mutate(r: &mut R, text: &str, n: usize) -> String {
    let mut tokens: Vec<String> = Vec::new();
    let b: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < b.len() {
        let s = i;
        if b[i] == '/' && b.get(i + 1) == Some(&'/') { while i < b.len() && b[i] != '\n' { i += 1 } }
        else if b[i].is_alphanumeric() || b[i] == '_' { while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') { i += 1 } }
        else if b[i].is_whitespace() { while i < b.len() && b[i].is_whitespace() { i += 1 } }
        else {
            let three: String = b[i..(i + 3).min(b.len())].iter().collect();
            let two: String = three.chars().take(2).collect();
            i += if ["<<%", "==>"].contains(&three.as_str()) { 3 } else if ["<=", ">=", "==", "!=", "&&", "||", "+%", "-%", "*%", ">>", "->", "=>", "..", "+=", "-=", "/=", "*=", "^=", "|=", "&="].contains(&two.as_str()) { 2 } else { 1 };
        }
        tokens.push(b[s..i].iter().collect());
    }
    let words: Vec<String> = tokens.iter().filter(|t| t.len() <= 8 && t.starts_with(|c: char| c.is_lowercase()) && !["fn", "let", "mut", "if", "else", "while", "for", "in", "return", "as", "u8", "u16", "u32", "u64", "i32", "i64", "usize", "bool", "match", "pub", "struct", "enum", "true", "false", "break", "continue", "invariant", "decreases", "requires", "ensures", "spec", "const", "result"].contains(&t.as_str())).cloned().collect();
    for _ in 0..n {
        for _ in 0..50 {
            let k = r.below(tokens.len());
            let t = tokens[k].clone();
            let new = if let Some((_, alt)) = CHANGES.iter().find(|(old, _)| *old == t).filter(|_| r.chance(80)) { r.pick(alt).to_owned() }
                else if t.starts_with(|c: char| c.is_ascii_digit()) && t.len() < 12 {
                    let hex = t.strip_prefix("0x");
                    let Ok(v) = u64::from_str_radix(hex.unwrap_or(&t), if hex.is_some() { 16 } else { 10 }) else { continue };
                    let v = match r.below(4) { 0 => v ^ 1 << r.below(8), 1 => v.wrapping_add(1), 2 => v.saturating_sub(1), _ => v / 2 };
                    if hex.is_some() { format!("0x{v:x}") } else { v.to_string() }
                }
                else if words.contains(&t) { words[r.below(words.len())].clone() }
                else { continue };
            if new != t { tokens[k] = new; break; }
        }
    }
    tokens.concat()
}

fn front(text: &str) -> Result<Program, String> {
    let text = if text.contains("fn main(") { text.to_owned() } else { format!("{text}\nfn main() {{}}\n") };
    let o = makoto_front::Options { package: "cdiff".into(), granted: None };
    let mut last = String::new();
    for profile in [makoto_front::LanguageProfile::V0_1, makoto_front::LanguageProfile::V0_2] {
        match std::panic::catch_unwind(|| makoto_front::check_linked_package_as(profile, &[("src/main.mkt", text.as_bytes())], &o, &[])) {
            Ok(Ok(x)) => return Ok(x.program),
            Ok(Err(e)) => last = format!("{e:?}").chars().take(200).collect(),
            Err(_) => return Err("PANIC in the front end".into()),
        }
    }
    Err(last)
}

fn main() {
    let (mut files, mut mutations, mut count, mut seed, mut keep, mut plant) = (Vec::new(), 0usize, 60usize, 0u64, None, Vec::new());
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut number = || args.next().unwrap().parse::<u64>().unwrap();
        match a.as_str() {
            "--mutations" => mutations = number() as usize,
            "--cases" => count = number() as usize,
            "--seed" => seed = number(),
            "--plant" => plant.push((args.next().unwrap(), args.next().unwrap())),
            "--work" => keep = args.next().map(PathBuf::from),
            _ => files.push(PathBuf::from(a)),
        }
    }
    let dir = keep.expect("--work DIR is required");
    std::fs::create_dir_all(&dir).unwrap();
    for file in &files {
        let name = file.file_name().unwrap().to_string_lossy().into_owned();
        let source = std::fs::read_to_string(file).unwrap();
        for m in 0..=mutations {
            let at = seed.wrapping_mul(1_000_003).wrapping_add(m as u64);
            let (label, program, text) = if name.ends_with(".json") {
                if m > 0 { break; }
                (name.clone(), serde_json::from_str::<Program>(&source).map_err(|e| e.to_string()), source.clone())
            } else if m == 0 { (name.clone(), front(&source), source.clone()) } else {
                let mut r = R(at ^ name.len() as u64);
                let mut found = (Err("no accepted change".to_owned()), String::new());
                for _ in 0..40 {
                    let n = 1 + r.below(2);
                    let t = mutate(&mut r, &source, n);
                    if let Ok(p) = front(&t) { found = (Ok(p), t); break; }
                }
                (format!("{name}~{at}"), found.0, found.1)
            };
            let line = match program.and_then(|p| check(&p, &label, at, count, &dir, &plant)) {
                Err(e) => serde_json::json!({"program": label, "skipped": e}),
                Ok(r) => {
                    if !r.different.is_empty() { std::fs::write(dir.join(format!("found-{label}")), &text).unwrap(); }
                    serde_json::json!({"program": label, "functions": r.functions, "with_heap_values": r.owning, "returned": r.returned, "faults": r.faults, "without_result": r.limited,
                        "not_run": r.not_run, "different": r.different, "rewrites": r.rewrites, "planted": r.planted})
                }
            };
            println!("{line}");
        }
    }
}
