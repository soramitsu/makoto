//! The obligations that Ukehi generates for programs in the fragment of
//! `DataGoalGen.lean`. Run in a disposable source tree. Every program passes
//! the real validator. A goal is written as one line, with its variables
//! replaced by the positions of their binders. With the argument `directed` the
//! random programs are left out.
use makoto_core::*;
use makoto_validate::build::*;
use std::{collections::BTreeSet, env, fmt::Write as _, fs, path::Path};
use ukehi::term::{Bid, Bv, Carrier, Op, Pat, Term};

const M: &str = "main";

fn carrier(c: &Carrier) -> String {
    match c {
        Carrier::Unit => "Unit".into(),
        Carrier::Bool => "Bool".into(),
        Carrier::Int => "Int".into(),
        Carrier::List(c) => format!("(List {})", carrier(c)),
        Carrier::Option(c) => format!("(Option {})", carrier(c)),
        Carrier::Named { module, name } => format!("{module}.{name}"),
        other => panic!("outside the fragment: {other:?}"),
    }
}

/// `ids` are the binders of the goal, `inner` those of the quantifiers around the
/// term. An inner binder is written with the class and number of its spelling.
fn term(t: &Term, ids: &[Bid], inner: &[Bid]) -> String {
    let one = |x: &Term| term(x, ids, inner);
    let all = |xs: &[&Term]| xs.iter().map(|x| one(x)).collect::<Vec<_>>().join(" ");
    let quantified = |name: &str, x: &Bv, c: &Carrier, body: &Term| {
        let mut inner = inner.to_vec();
        inner.push(x.id);
        let class = x.spelling().split('_').next().unwrap();
        format!("({name} {class}:{} {})", carrier(c), term(body, ids, &inner))
    };
    match t {
        Term::Var(i) => match inner.iter().rposition(|id| i == id) {
            Some(i) => format!("q{i}"),
            None => format!("v{}", ids.iter().position(|id| i == id).expect("free variable")),
        },
        Term::Int(n) => format!("i{n}"),
        Term::Nat(n) => format!("n{n}"),
        Term::True => "T".into(),
        Term::False => "F".into(),
        Term::BTrue => "t".into(),
        Term::BFalse => "f".into(),
        Term::Unit => "u".into(),
        Term::Not(a) => format!("(not {})", one(a)),
        Term::Neg(a) => format!("(neg {})", one(a)),
        Term::BNot(a) => format!("(bnot {})", one(a)),
        Term::Ite(c, a, b) => format!("(ite {})", all(&[c, a, b])),
        Term::CIte(_, c, a, b) => format!("(cite {})", all(&[c, a, b])),
        Term::Forall(x, c, a) => quantified("all", x, c, a),
        Term::Exists(x, c, a) => quantified("any", x, c, a),
        Term::Ctor { module, ty, variant } => format!("{module}.{ty}.{variant}"),
        Term::SpecFn { module, name } => format!("(fn {module}.{name})"),
        Term::Match(s, arms) => {
            let arms = arms.iter().map(|(pat, body)| match pat {
                Pat::Some(Some(x)) => {
                    let mut inner = inner.to_vec();
                    inner.push(x.id);
                    let class = x.spelling().split('_').next().unwrap();
                    format!(" (some:{class} {})", term(body, ids, &inner))
                }
                Pat::Some(None) => format!(" (some {})", one(body)),
                Pat::None => format!(" (none {})", one(body)),
                Pat::Wild => format!(" (_ {})", one(body)),
                Pat::Ctor { module, ty, variant } => format!(" ({module}.{ty}.{variant} {})", one(body)),
            });
            format!("(match {}{})", one(s), arms.collect::<String>())
        }
        Term::Proj(a, f) => format!("(proj {f} {})", one(a)),
        Term::StructLit(c, fs) => {
            let fs: Vec<_> = fs.iter().map(|(f, a)| format!("({f} {})", one(a))).collect();
            format!("(struct {} {})", carrier(c), fs.join(" "))
        }
        Term::StructUpdate(a, f, v) => format!("(with {} {f} {})", one(a), one(v)),
        Term::ListLit(c, xs) => format!("(list {}{})", carrier(c), xs.iter().map(|x| format!(" {}", one(x))).collect::<String>()),
        Term::NoneLit(c) => format!("(none {})", carrier(c)),
        Term::App(f, xs) => match &**f {
            Term::Const(name) => format!("({name} {})", all(&xs.iter().collect::<Vec<_>>())),
            Term::Ctor { .. } | Term::SpecFn { .. } => format!("({} {})", one(f), all(&xs.iter().collect::<Vec<_>>())),
            _ => panic!("outside the fragment: {f:?}"),
        },
        Term::Infix(op, a, b) => {
            let name = match op {
                Op::Add => "add",
                Op::Sub => "sub",
                Op::Mul => "mul",
                Op::Div => "div",
                Op::Mod => "mod",
                Op::Eq => "eq",
                Op::Ne => "ne",
                Op::Lt => "lt",
                Op::Le => "le",
                Op::Gt => "gt",
                Op::Ge => "ge",
                Op::And => "and",
                Op::Or => "or",
                Op::Imp => "imp",
                Op::Iff => "iff",
            };
            format!("({name} {})", all(&[a, b]))
        }
        other => panic!("outside the fragment: {other:?}"),
    }
}

fn check(name: &str, p: &Program) -> ukehi::Obligations {
    let told = |ds: Vec<makoto_base::Diagnostic>| ds.into_iter().map(|d| d.message).collect::<Vec<_>>().join("\n");
    makoto_validate::validate(p).unwrap_or_else(|ds| panic!("{name}: {}", told(ds)));
    ukehi::enumerate_with(p, ukehi::Rules::V2).unwrap_or_else(|ds| panic!("{name}: {}", told(ds)))
}

/// Write the program and the goals of each of its functions.
fn observe(folder: &Path, name: &str, p: &Program) -> usize {
    let obs = check(name, p);
    assert!(obs.ledger.is_empty());
    let mut out = String::new();
    let mut seen = 0;
    for (i, f) in p.fns.iter().enumerate() {
        if f.body.is_none() {
            continue;
        }
        let item = f.name.to_string();
        writeln!(out, "function {i}").unwrap();
        for o in obs.list.iter().filter(|o| o.item == item) {
            let ids: Vec<Bid> = o.goal.binders.iter().map(|b| b.bv.id).collect();
            assert_eq!(ids.iter().collect::<BTreeSet<_>>().len(), ids.len());
            let id = o.id.strip_prefix(&item).unwrap();
            let binders: Vec<_> = o.goal.binders.iter().map(|b| format!("{}:{}", b.bv.spelling(), carrier(&b.carrier))).collect();
            let hyps: Vec<_> = o.goal.hyps.iter().map(|h| term(&h.term, &ids, &[])).collect();
            writeln!(out, "{id} [{}] [{}] {}", binders.join(" "), hyps.join(" "), term(&o.goal.claim, &ids, &[])).unwrap();
            seen += 1;
        }
    }
    // The specification functions have obligations of their own.
    let of_specs = obs.list.iter().filter(|o| p.spec_fns.iter().any(|f| f.name.to_string() == o.item)).count();
    assert_eq!(seen + of_specs, obs.list.len());
    fs::write(folder.join(format!("{name}.json")), p.to_canonical_json().unwrap()).unwrap();
    fs::write(folder.join(format!("{name}.goals")), out).unwrap();
    seen
}

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())].clone()
    }
}

const TYPES: [IntTy; 11] = [
    IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize, IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64,
    IntTy::U128, IntTy::I128,
];

type Known = BTreeSet<LocalId>;

struct Gen<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    ints: [IntTy; 2],
    params: Vec<LocalId>,
    vars: Vec<LocalId>,
    loops: Vec<Option<Known>>,
    /// Whether a formula may use `old`.
    past: bool,
    diverges: bool,
    /// The aggregate types of the function. Without them it is a scalar one.
    parts: Vec<Ty>,
    /// The functions that the body may call, and whether it called itself.
    peers: Vec<Peer>,
    own: Option<FnId>,
    recursive: bool,
    /// The exclusive parameters.
    changes: Vec<LocalId>,
    /// The parameters that are slices.
    strips: Vec<LocalId>,
}

/// A function that others call with values and loans.
#[derive(Clone)]
struct Peer {
    id: FnId,
    modes: Vec<ParamMode>,
    params: Vec<Ty>,
    ret: Ty,
    diverges: bool,
}

/// The fields of a value of type `t` in variant `k`, for a struct those of `k = 0`.
fn fields(t: &Ty, k: u32) -> Vec<Ty> {
    match t {
        Ty::Struct(PAIR) => vec![int(), Ty::Bool],
        Ty::Struct(NEST) => vec![Ty::Struct(PAIR), array(byte(), 3), option(int())],
        Ty::Enum(COLOR) => vec![],
        Ty::Enum(SHAPE) => vec![vec![], vec![int()], vec![int(), byte()], vec![Ty::Struct(PAIR), option(byte())]][k as usize].clone(),
        Ty::Option(t) => if k == 0 { vec![] } else { vec![(**t).clone()] },
        _ => panic!("{t:?} has no fields"),
    }
}

fn variants(t: &Ty) -> u32 {
    match t {
        Ty::Enum(COLOR) => 3,
        Ty::Enum(SHAPE) => 4,
        Ty::Option(_) => 2,
        _ => 0,
    }
}

impl Gen<'_> {
    fn known(&self, init: &Known, t: &Ty) -> Vec<LocalId> {
        init.iter().copied().filter(|l| self.f.ty(*l) == t).collect()
    }

    fn constant(&mut self, t: IntTy) -> i128 {
        let top = if t == IntTy::U128 { i128::MAX } else { t.max() };
        let edge = [0, 1, 2, 3, 7, top, t.min(), top - 1];
        self.dice.pick(&edge)
    }

    fn int(&mut self, init: &Known, t: IntTy) -> Operand {
        let have = self.known(init, &Ty::Int(t));
        if have.is_empty() || self.dice.chance(25) {
            let v = self.constant(t);
            cint(v, t)
        } else {
            copy(self.dice.pick(&have))
        }
    }

    fn flag(&mut self, init: &Known) -> Operand {
        let have = self.known(init, &Ty::Bool);
        if have.is_empty() || self.dice.chance(10) { cbool(self.dice.chance(50)) } else { copy(self.dice.pick(&have)) }
    }

    fn rvalue(&mut self, init: &Known, t: &Ty) -> Rvalue {
        use BinOp as B;
        let Ty::Int(t) = t else {
            if self.dice.chance(15) {
                return if self.dice.chance(50) { un(UnOp::Not, self.flag(init)) } else { use_(self.flag(init)) };
            }
            if self.dice.chance(10) {
                let op = self.dice.pick(&[B::Eq, B::Ne]);
                return bin(op, self.flag(init), self.flag(init));
            }
            let t = self.dice.pick(&self.ints.clone());
            let op = self.dice.pick(&[B::Eq, B::Ne, B::Lt, B::Le, B::Gt, B::Ge]);
            return bin(op, self.int(init, t), self.int(init, t));
        };
        match self.dice.below(12) {
            0 => use_(self.int(init, *t)),
            1 => un(UnOp::BitNot, self.int(init, *t)),
            2 if t.signed() => un(UnOp::Neg, self.int(init, *t)),
            3 | 4 => {
                let from = self.dice.pick(&self.ints.clone());
                let x = self.int(init, from);
                if self.dice.chance(50) { cast(x, *t) } else { cast_wrap(x, *t) }
            }
            5 => {
                let have = self.known(init, &Ty::Int(*t));
                if have.is_empty() { use_(self.int(init, *t)) } else { Rvalue::Load(pl(self.dice.pick(&have))) }
            }
            6 | 7 => {
                let op = self.dice.pick(&[B::Shl, B::ShlWrap, B::Shr]);
                let have = self.known(init, &Ty::Int(IntTy::U32));
                let by = if have.is_empty() || self.dice.chance(40) {
                    cint([0, 1, 5, 7, 8, 31, 64, 200][self.dice.below(8)], IntTy::U32)
                } else {
                    copy(self.dice.pick(&have))
                };
                bin(op, self.int(init, *t), by)
            }
            _ => {
                let op = self.dice.pick(&[
                    B::Add, B::Sub, B::Mul, B::AddWrap, B::SubWrap, B::MulWrap, B::Div, B::Rem, B::BitAnd, B::BitOr, B::BitXor,
                ]);
                bin(op, self.int(init, *t), self.int(init, *t))
            }
        }
    }

    fn temp(&mut self, init: &mut Known, t: Ty, out: &mut Block) -> LocalId {
        let rv = self.rvalue(init, &t);
        let l = self.f.temp(t);
        out.push(let_(l, rv));
        init.insert(l);
        l
    }

    /// A value of any type, built through temporaries if no local has it.
    fn value(&mut self, init: &mut Known, t: &Ty, out: &mut Block) -> Operand {
        match t {
            Ty::Int(t) => return self.int(init, *t),
            Ty::Bool => return self.flag(init),
            _ => {}
        }
        let have = self.known(init, t);
        if !have.is_empty() && self.dice.chance(60) {
            return copy(self.dice.pick(&have));
        }
        let rv = match t {
            Ty::Struct(id) => {
                let fields = fields(t, 0).iter().map(|t| self.value(init, t, out)).collect();
                Rvalue::Struct { ty: *id, fields }
            }
            Ty::Enum(id) => {
                let k = self.dice.below(variants(t) as usize) as u32;
                let fields = fields(t, k).iter().map(|t| self.value(init, t, out)).collect();
                variant(*id, k, fields)
            }
            Ty::Option(t) => if self.dice.chance(30) { Rvalue::None } else { Rvalue::Some(self.value(init, t, out)) },
            Ty::Array(t, n) => {
                if self.dice.chance(40) {
                    Rvalue::Repeat { elem: self.value(init, t, out), len: *n }
                } else {
                    Rvalue::Array((0..*n).map(|_| self.value(init, t, out)).collect())
                }
            }
            _ => panic!("no value of {t:?}"),
        };
        let l = self.f.temp(t.clone());
        out.push(let_(l, rv));
        init.insert(l);
        copy(l)
    }

    /// A place within one of `roots`, after its checks, with its type.
    fn place(&mut self, init: &mut Known, root: LocalId, out: &mut Block) -> (Place, Ty) {
        let (mut q, mut t) = (pl(root), self.f.ty(root).clone());
        while matches!(t, Ty::Slice(_)) || self.dice.chance(75) {
            match t.clone() {
                Ty::Struct(_) => {
                    let ts = fields(&t, 0);
                    let i = self.dice.below(ts.len());
                    q.proj.push(Proj::Field(i as u32));
                    t = ts[i].clone();
                }
                Ty::Array(e, n) => {
                    let at = if self.dice.chance(50) { cint(self.dice.below(n as usize + 1) as i128, IntTy::Usize) } else { self.int(init, IntTy::Usize) };
                    let k = self.f.temp(index());
                    out.push(bounds_check(k, at, q.clone()));
                    init.insert(k);
                    q = pl_index(q, k);
                    t = *e;
                }
                Ty::Slice(e) => {
                    let at = self.int(init, IntTy::Usize);
                    let k = self.f.temp(index());
                    out.push(bounds_check(k, at, q.clone()));
                    init.insert(k);
                    q = pl_index(q, k);
                    t = *e;
                }
                Ty::Enum(_) | Ty::Option(_) => {
                    let k = self.dice.below(variants(&t) as usize) as u32;
                    out.push(variant_check(q.clone(), k));
                    let ts = fields(&t, k);
                    if ts.is_empty() {
                        break;
                    }
                    let i = self.dice.below(ts.len());
                    q = pl_payload(q, k, i as u32);
                    t = ts[i].clone();
                }
                _ => break,
            }
        }
        (q, t)
    }

    /// A statement about aggregates.
    fn part(&mut self, init: &mut Known, depth: usize, out: &mut Block) -> bool {
        let whole: Vec<_> = init.iter().copied().filter(|l| self.parts.contains(self.f.ty(*l))).collect();
        let t = self.dice.pick(&self.parts.clone());
        if whole.is_empty() || self.dice.chance(15) {
            self.value(init, &t, out);
            return true;
        }
        let root = self.dice.pick(&whole);
        match self.dice.below(if depth == 0 { 8 } else { 12 }) {
            0 | 1 => {
                let vars: Vec<_> = self.vars.iter().copied().filter(|l| self.parts.contains(self.f.ty(*l))).collect();
                let x = self.dice.pick(&vars);
                let t = self.f.ty(x).clone();
                let v = self.value(init, &t, out);
                out.push(assign(pl(x), v));
                init.insert(x);
            }
            2..=4 => {
                let (q, t) = self.place(init, root, out);
                let (t, rv) = match t {
                    Ty::Array(..) if self.dice.chance(50) => (index(), Rvalue::Len(q)),
                    Ty::Enum(_) | Ty::Option(_) if self.dice.chance(50) => (Ty::Int(IntTy::U32), tag(q)),
                    _ => (t, Rvalue::Load(q)),
                };
                let l = self.f.temp(t);
                out.push(let_(l, rv));
                init.insert(l);
            }
            5 | 6 => {
                let whole: Vec<_> = whole.into_iter().filter(|l| self.vars.contains(l)).collect();
                if whole.is_empty() {
                    return true;
                }
                let root = self.dice.pick(&whole);
                // The value first. It may use other checks.
                let mut end = Block::new();
                let (q, t) = self.place(init, root, &mut end);
                let v = self.value(init, &t, out);
                out.extend(end);
                out.push(assign(q, v));
            }
            7 => {
                let t = self.f.ty(root).clone();
                let v = self.value(init, &t, out);
                let l = self.f.temp(Ty::Bool);
                let op = self.dice.pick(&[BinOp::Eq, BinOp::Ne]);
                out.push(let_(l, bin(op, copy(root), v)));
                init.insert(l);
            }
            _ => return self.cases(init, depth, out),
        }
        true
    }

    /// A `Switch`, and whether its end can be reached.
    fn cases(&mut self, init: &mut Known, depth: usize, out: &mut Block) -> bool {
        let pool: Vec<_> = init.iter().copied().filter(|l| variants(self.f.ty(*l)) > 0).collect();
        let (on, t) = if pool.is_empty() || self.dice.chance(15) {
            let t = if self.dice.chance(50) { Ty::Bool } else { Ty::Int(self.ints[0]) };
            (self.value(init, &t, out), t)
        } else {
            let l = self.dice.pick(&pool);
            (copy(l), self.f.ty(l).clone())
        };
        let mut heads: Vec<(Pattern, Vec<LocalId>)> = vec![];
        match &t {
            Ty::Bool => {
                let first = self.dice.chance(50);
                heads.extend([first, !first].map(|b| (Pattern::Bool(b), vec![])));
            }
            Ty::Int(t) => {
                let (least, most) = (IntTy::min(*t), IntTy::max(*t));
                for v in [0, 1, most, least].iter().take(1 + self.dice.below(4)) {
                    let q = Pattern::Int(v.to_string());
                    if !heads.iter().any(|(r, _)| *r == q) {
                        heads.push((q, vec![]));
                    }
                }
            }
            _ => {
                let n = variants(&t);
                let first = self.dice.below(n as usize) as u32;
                for k in 0..n {
                    let k = (first + k) % n;
                    let ts = fields(&t, k);
                    let mut within = vec![];
                    let mut binds = vec![];
                    for t in &ts {
                        binds.push(if self.dice.chance(75) {
                            let l = self.f.local("e", t.clone());
                            within.push(l);
                            Some(l)
                        } else {
                            None
                        });
                    }
                    let q = match (&t, k) {
                        (Ty::Option(_), 0) => Pattern::None,
                        (Ty::Option(_), _) => Pattern::Some(binds[0]),
                        _ if ts.is_empty() => Pattern::Variant(k),
                        _ => Pattern::Bind { variant: k, binds },
                    };
                    heads.push((q, within));
                }
            }
        }
        if matches!(t, Ty::Int(_)) || self.dice.chance(25) {
            let keep = if matches!(t, Ty::Int(_)) { heads.len() } else { 1 + self.dice.below(heads.len() - 1) };
            heads.truncate(keep);
            heads.push((Pattern::Wildcard, vec![]));
        }
        let mut arms = vec![];
        let mut after: Option<Known> = None;
        for (q, within) in heads {
            let mut inner = init.clone();
            inner.extend(within.iter().copied());
            let (code, end) = if self.dice.chance(75) { self.block(&mut inner, depth - 1) } else { (vec![], true) };
            arms.push((q, code));
            if end {
                inner.retain(|l| !within.contains(l));
                after = Some(match after {
                    None => inner,
                    Some(o) => o.intersection(&inner).copied().collect(),
                });
            }
        }
        out.push(switch(on, arms));
        match after {
            Some(k) => {
                *init = k;
                true
            }
            None => false,
        }
    }

    /// A component of an aggregate as an expression. Enums end the path.
    fn component(&mut self, over: &[LocalId]) -> Option<Spec> {
        let have: Vec<_> = over.iter().copied().filter(|l| self.parts.contains(self.f.ty(*l)) || self.strips.contains(l)).collect();
        if have.is_empty() {
            return None;
        }
        let l = self.dice.pick(&have);
        let mut e = self.f.var(l);
        if self.past && self.params.contains(&l) && self.dice.chance(20) {
            e = s_old(e);
        }
        while self.dice.chance(80) {
            match e.ty.clone() {
                Ty::Struct(_) => {
                    let ts = fields(&e.ty, 0);
                    let i = self.dice.below(ts.len());
                    e = s_field(e, i as u32, ts[i].clone());
                }
                Ty::Array(_, n) => {
                    let at = if self.dice.chance(70) { s_int(self.dice.below(n as usize + 1) as i128) } else { self.number(&[], 0) };
                    e = s_index(s_view(e), at);
                }
                Ty::Slice(_) => {
                    let at = if self.dice.chance(60) { s_int(self.dice.below(4) as i128) } else { self.number(over, 0) };
                    e = s_index(s_view(e), at);
                }
                _ => break,
            }
        }
        Some(e)
    }

    /// The same component as an integer or a formula.
    fn measured(&mut self, over: &[LocalId]) -> Option<Spec> {
        let e = self.component(over)?;
        Some(match e.ty.clone() {
            Ty::Int(_) => s_lift(e),
            Ty::Array(..) | Ty::Slice(_) => s_len(s_view(e)),
            Ty::Enum(_) | Ty::Option(_) => Spec::new(SpecKind::Tag(Box::new(e)), Ty::MathInt, makoto_base::Span::DUMMY),
            _ => return None,
        })
    }

    /// A formula about aggregates.
    fn about(&mut self, over: &[LocalId], depth: usize) -> Option<Spec> {
        let e = self.component(over)?;
        let op = self.dice.pick(&[SpecBinOp::Eq, SpecBinOp::Ne]);
        Some(match e.ty.clone() {
            Ty::Bool => e,
            Ty::Array(t, n) if depth > 0 && self.dice.chance(70) => {
                let open = self.f.range_binder("k", s_int(0), s_int(n as i128));
                let x = s_index(s_view(e), s_bound(&open));
                let v = self.literal(&t);
                let body = if matches!(*t, Ty::Bool) { s_iff(x, v) } else { s_bin(op, x, v) };
                if self.dice.chance(60) { s_forall(vec![open], body) } else { s_exists(vec![open], body) }
            }
            Ty::Slice(t) => {
                let end = if self.dice.chance(70) { s_len(s_view(e.clone())) } else { s_int(3) };
                let open = self.f.range_binder("k", s_int(0), end);
                let x = s_index(s_view(e), s_bound(&open));
                let v = self.literal(&t);
                let body = if matches!(*t, Ty::Bool) { s_iff(x, v) } else { s_bin(op, x, v) };
                if self.dice.chance(60) { s_forall(vec![open], body) } else { s_exists(vec![open], body) }
            }
            t @ (Ty::Array(..) | Ty::Struct(_) | Ty::Enum(_) | Ty::Option(_)) if self.dice.chance(25) => {
                let x = self.f.binder("x", t.clone());
                let body = s_bin(op, s_bound(&x), e);
                if self.dice.chance(50) { s_forall(vec![x], body) } else { s_exists(vec![x], body) }
            }
            t => {
                let v = self.literal(&t);
                s_bin(op, e, v)
            }
        })
    }

    /// A closed expression of any type.
    fn literal(&mut self, t: &Ty) -> Spec {
        match t {
            Ty::Int(t) => s_mint(self.dice.below(3) as i128, *t),
            Ty::Bool => s_bool(self.dice.chance(50)),
            Ty::Struct(id) => {
                let xs = fields(t, 0).iter().map(|t| self.literal(t)).collect();
                s_struct(*id, xs)
            }
            Ty::Enum(id) => {
                let k = self.dice.below(variants(t) as usize) as u32;
                let xs = fields(t, k).iter().map(|t| self.literal(t)).collect();
                Spec::new(SpecKind::Variant(*id, k, xs), t.clone(), makoto_base::Span::DUMMY)
            }
            Ty::Option(t) => if self.dice.chance(40) { s_none((**t).clone()) } else { s_some(self.literal(t)) },
            Ty::Array(t, n) => if self.dice.chance(50) {
                s_repeat(self.literal(t), *n)
            } else {
                let xs = (0..*n).map(|_| self.literal(t)).collect();
                s_array((**t).clone(), xs)
            },
            _ => panic!("no literal of {t:?}"),
        }
    }

    /// An integer expression over some locals, at type `int`.
    fn number(&mut self, over: &[LocalId], depth: usize) -> Spec {
        use SpecBinOp as S;
        if !(self.parts.is_empty() && self.strips.is_empty()) && self.dice.chance(35) {
            if let Some(e) = self.measured(over) {
                return e;
            }
        }
        if depth == 0 || self.dice.chance(30) {
            let have: Vec<_> = over.iter().copied().filter(|l| matches!(self.f.ty(*l), Ty::Int(_))).collect();
            if have.is_empty() || self.dice.chance(25) {
                let t = self.ints[0];
                return match self.dice.below(4) {
                    0 => s_lift(s_max(t)),
                    1 => s_lift(s_min(t)),
                    _ => s_int([0, 1, -1, 2, 10, 255][self.dice.below(6)]),
                };
            }
            let l = self.dice.pick(&have);
            let v = self.f.var(l);
            return s_lift(if self.past && self.params.contains(&l) && self.dice.chance(20) { s_old(v) } else { v });
        }
        match self.dice.below(10) {
            0 => s_neg(self.number(over, depth - 1)),
            1 => {
                let c = self.formula(over, depth - 1);
                s_if(c, self.number(over, depth - 1), self.number(over, depth - 1))
            }
            2 => {
                let b = self.f.binder("k", Ty::MathInt);
                let v = self.number(over, depth - 1);
                let body = s_add(s_bound(&b), self.number(over, depth - 1));
                s_let(b, v, body)
            }
            3 | 4 => self.machine(over, depth),
            _ => {
                let op = self.dice.pick(&[S::Add, S::Sub, S::Mul, S::Div, S::Mod]);
                s_bin(op, self.number(over, depth - 1), self.number(over, depth - 1))
            }
        }
    }

    fn machine(&mut self, over: &[LocalId], depth: usize) -> Spec {
        use MachineOp as O;
        let t = self.dice.pick(&self.ints.clone());
        let one = |g: &mut Self, t: IntTy| {
            let have: Vec<_> = over.iter().copied().filter(|l| *g.f.ty(*l) == Ty::Int(t)).collect();
            if have.is_empty() || g.dice.chance(20) { s_mint([0, 1, 5][g.dice.below(3)], t) } else { g.f.var(g.dice.pick(&have)) }
        };
        let a = one(self, t);
        let e = match self.dice.below(9) {
            0 => s_machine(O::BitNot, t, vec![a]),
            1 => {
                let x = self.number(over, depth - 1);
                s_machine(O::CastWrap, t, vec![x])
            }
            2 => {
                let x = self.number(over, depth - 1);
                s_machine(O::Cast, t, vec![x])
            }
            3 | 4 => {
                let k = one(self, IntTy::U32);
                let op = self.dice.pick(&[O::Shl, O::ShlWrap, O::Shr]);
                s_machine(op, t, vec![a, k])
            }
            _ => {
                let b = one(self, t);
                let op = self.dice.pick(&[O::BitAnd, O::BitOr, O::BitXor, O::AddWrap, O::SubWrap, O::MulWrap]);
                s_machine(op, t, vec![a, b])
            }
        };
        s_lift(e)
    }

    fn formula(&mut self, over: &[LocalId], depth: usize) -> Spec {
        use SpecBinOp as S;
        if !(self.parts.is_empty() && self.strips.is_empty()) && self.dice.chance(35) {
            if let Some(e) = self.about(over, depth) {
                return e;
            }
        }
        if depth > 0 && self.dice.chance(45) {
            return match self.dice.below(8) {
                0 => s_not(self.formula(over, depth - 1)),
                1 => {
                    let c = self.formula(over, depth - 1);
                    s_if(c, self.formula(over, depth - 1), self.formula(over, depth - 1))
                }
                2 => {
                    let b = self.f.binder("q", Ty::Bool);
                    let v = self.formula(over, depth - 1);
                    let body = s_or(s_bound(&b), self.formula(over, depth - 1));
                    s_let(b, v, body)
                }
                _ => {
                    let op = self.dice.pick(&[S::And, S::Or, S::Implies, S::Iff, S::Eq, S::Ne]);
                    s_bin(op, self.formula(over, depth - 1), self.formula(over, depth - 1))
                }
            };
        }
        let have: Vec<_> = over.iter().copied().filter(|l| *self.f.ty(*l) == Ty::Bool).collect();
        if !have.is_empty() && self.dice.chance(30) {
            let l = self.dice.pick(&have);
            return self.f.var(l);
        }
        if self.dice.chance(5) {
            return s_bool(self.dice.chance(50));
        }
        let op = self.dice.pick(&[S::Eq, S::Ne, S::Lt, S::Le, S::Gt, S::Ge]);
        s_bin(op, self.number(over, depth), self.number(over, depth))
    }

    /// Some statements, and whether their end can be reached.
    /// A place of type `t`: a local, or a field or an element of one.
    fn lent(&mut self, init: &mut Known, t: &Ty, out: &mut Block) -> Place {
        if let Ty::Slice(e) = t {
            return self.strip(init, e, &[], false, out);
        }
        let mut places: Vec<Place> = self.known(init, t).into_iter().map(pl).collect();
        let mut rows = vec![];
        for l in init.iter().copied() {
            match self.f.ty(l).clone() {
                Ty::Array(e, _) | Ty::Slice(e) if *e == *t => rows.push(pl(l)),
                u @ Ty::Struct(_) => {
                    for (i, e) in fields(&u, 0).iter().enumerate() {
                        let q = pl_field(l, &[i as u32]);
                        match e {
                            e if e == t => places.push(q),
                            Ty::Array(e, _) if **e == *t => rows.push(q),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        if !rows.is_empty() && self.dice.chance(50) {
            let q = self.dice.pick(&rows);
            let k = self.f.temp(Ty::Int(IntTy::Usize));
            let at = self.int(init, IntTy::Usize);
            out.push(bounds_check(k, at, q.clone()));
            return pl_index(q, k);
        }
        if !places.is_empty() && self.dice.chance(85) {
            return self.dice.pick(&places);
        }
        match t {
            Ty::Int(_) | Ty::Bool => pl(self.temp(init, t.clone(), out)),
            _ => match self.value(init, t, out) {
                Operand::Copy(l) => pl(l),
                other => panic!("{other:?} is no local"),
            },
        }
    }

    /// A place of type `t` that the function may change, outside the locals `taken`.
    fn given(&mut self, init: &mut Known, t: &Ty, taken: &[LocalId], out: &mut Block) -> Place {
        if let Ty::Slice(e) = t {
            return self.strip(init, e, taken, true, out);
        }
        let (mut places, mut rows) = (vec![], vec![]);
        for l in self.vars.iter().chain(&self.changes).copied().filter(|l| init.contains(l) && !taken.contains(l)) {
            let u = self.f.ty(l).clone();
            let parts = if let Ty::Struct(_) = u { fields(&u, 0) } else { vec![] };
            let parts = parts.into_iter().enumerate().map(|(i, e)| (pl_field(l, &[i as u32]), e));
            for (q, e) in std::iter::once((pl(l), u.clone())).chain(parts) {
                match e {
                    e if e == *t => places.push(q),
                    Ty::Array(e, _) | Ty::Slice(e) if *e == *t => rows.push(q),
                    _ => {}
                }
            }
        }
        if !rows.is_empty() && self.dice.chance(50) {
            let q = self.dice.pick(&rows);
            let k = self.f.temp(index());
            let at = self.int(init, IntTy::Usize);
            out.push(bounds_check(k, at, q.clone()));
            return pl_index(q, k);
        }
        if !places.is_empty() && self.dice.chance(85) {
            return self.dice.pick(&places);
        }
        let v = self.value(init, t, out);
        let z = self.f.local_mut("z", t.clone());
        out.push(assign(pl(z), v));
        init.insert(z);
        pl(z)
    }

    /// A slice or a whole array with elements of type `t`, which the function may
    /// change if `write` holds. No local of `taken` has it.
    fn strip(&mut self, init: &mut Known, t: &Ty, taken: &[LocalId], write: bool, out: &mut Block) -> Place {
        let mut rows = vec![];
        for l in init.iter().copied().filter(|l| !taken.contains(l) && (!write || self.vars.contains(l) || self.changes.contains(l))) {
            match self.f.ty(l).clone() {
                Ty::Array(e, _) | Ty::Slice(e) if *e == *t => rows.push(pl(l)),
                u @ Ty::Struct(_) => {
                    for (i, e) in fields(&u, 0).iter().enumerate() {
                        if matches!(e, Ty::Array(e, _) if **e == *t) {
                            rows.push(pl_field(l, &[i as u32]));
                        }
                    }
                }
                _ => {}
            }
        }
        if !rows.is_empty() && self.dice.chance(85) {
            return self.dice.pick(&rows);
        }
        let whole = array(t.clone(), 1 + self.dice.below(4) as u32);
        let v = self.value(init, &whole, out);
        let z = self.f.local_mut("z", whole);
        out.push(assign(pl(z), v));
        init.insert(z);
        pl(z)
    }

    /// A statement about a slice: its length, or an element that is read.
    fn row(&mut self, init: &mut Known, out: &mut Block) {
        let x = self.dice.pick(&self.strips.clone());
        let (t, rv) = if self.dice.chance(30) {
            (index(), Rvalue::Len(pl(x)))
        } else {
            let (q, t) = self.place(init, x, out);
            (t, Rvalue::Load(q))
        };
        let l = self.f.temp(t);
        out.push(let_(l, rv));
        init.insert(l);
    }

    /// A new value for an exclusive parameter or a part of it.
    fn change(&mut self, init: &mut Known, out: &mut Block) {
        let x = self.dice.pick(&self.changes.clone());
        let (mut later, mut end) = (init.clone(), Block::new());
        let (q, t) = self.place(&mut later, x, &mut end);
        let v = self.value(init, &t, out);
        init.extend(later);
        out.extend(end);
        out.push(assign(q, v));
    }

    /// A call. Its result goes to a temporary, and sometimes on to a variable.
    /// Nothing else in it names the local of an exclusive loan.
    fn reply(&mut self, init: &mut Known, out: &mut Block) {
        let peer = self.dice.pick(&self.peers.clone());
        let mut taken = vec![];
        let mut places = vec![];
        for (t, _) in peer.params.iter().zip(&peer.modes).filter(|(_, m)| **m == ParamMode::RefMut) {
            let q = self.given(init, t, &taken, out);
            taken.push(q.local);
            places.push(q);
        }
        let mut places = places.into_iter();
        let mut rest: Known = init.iter().copied().filter(|l| !taken.contains(l)).collect();
        let args = peer.params.iter().zip(&peer.modes).map(|(t, m)| match m {
            ParamMode::Ref => Arg::Shared(self.lent(&mut rest, t, out)),
            ParamMode::RefMut => Arg::Mut(places.next().unwrap()),
            _ => Arg::Value(self.value(&mut rest, t, out)),
        }).collect();
        init.extend(rest);
        let dst = (peer.ret != Ty::Unit).then(|| self.f.temp(peer.ret.clone()));
        out.push(call(dst, peer.id, args));
        self.recursive |= self.own == Some(peer.id);
        let Some(dst) = dst else { return };
        init.insert(dst);
        let same: Vec<_> = self.vars.iter().copied().filter(|x| *self.f.ty(*x) == peer.ret).collect();
        if !same.is_empty() && self.dice.chance(50) {
            let x = self.dice.pick(&same);
            out.push(assign(pl(x), copy(dst)));
            init.insert(x);
        }
    }

    fn block(&mut self, init: &mut Known, depth: usize) -> (Block, bool) {
        let mut out = vec![];
        for _ in 0..1 + self.dice.below(4) {
            if !self.peers.is_empty() && self.dice.chance(35) {
                self.reply(init, &mut out);
                continue;
            }
            if !self.changes.is_empty() && self.dice.chance(30) {
                self.change(init, &mut out);
                continue;
            }
            if !self.strips.is_empty() && self.dice.chance(35) {
                self.row(init, &mut out);
                continue;
            }
            if !self.parts.is_empty() && self.dice.chance(60) {
                if !self.part(init, depth, &mut out) {
                    return (out, false);
                }
                continue;
            }
            match self.dice.below(if depth == 0 { 5 } else { 12 }) {
                0 | 1 => {
                    let t = if self.dice.chance(30) { Ty::Bool } else { Ty::Int(self.dice.pick(&self.ints.clone())) };
                    self.temp(init, t, &mut out);
                }
                2..=4 => {
                    let x = self.dice.pick(&self.vars[..4].to_vec());
                    let t = self.f.ty(x).clone();
                    let l = self.temp(init, t, &mut out);
                    out.push(assign(pl(x), copy(l)));
                    init.insert(x);
                }
                5 | 6 => {
                    let c = self.flag(init);
                    let (mut a, mut b) = (init.clone(), init.clone());
                    let (yes, one) = self.block(&mut a, depth - 1);
                    let (no, two) = if self.dice.chance(70) { self.block(&mut b, depth - 1) } else { (vec![], true) };
                    out.push(if_(c, yes, no));
                    *init = match (one, two) {
                        (true, true) => a.intersection(&b).copied().collect(),
                        (true, false) => a,
                        (false, true) => b,
                        (false, false) => return (out, false),
                    };
                }
                7 | 8 => {
                    let (w, end) = self.cycle(init, depth);
                    out.push(w);
                    if !end {
                        return (out, false);
                    }
                }
                9 if self.dice.chance(25) => {
                    let done = self.finish(init);
                    out.extend(done);
                    return (out, false);
                }
                10 if self.dice.chance(10) => {
                    out.push(unreachable());
                    return (out, false);
                }
                _ => {
                    let open: Vec<usize> = (0..self.loops.len()).filter(|i| self.loops[*i].is_some()).collect();
                    if !open.is_empty() && self.dice.chance(60) {
                        let i = self.dice.pick(&open);
                        let d = (self.loops.len() - 1 - i) as u32;
                        if self.dice.chance(50) {
                            let old = self.loops[i].take().unwrap();
                            self.loops[i] = Some(old.intersection(init).copied().collect());
                            out.push(break_(d));
                        } else {
                            out.push(continue_(d));
                        }
                        return (out, false);
                    }
                }
            }
        }
        (out, true)
    }

    fn cycle(&mut self, init: &mut Known, depth: usize) -> (Stmt, bool) {
        let over: Vec<_> = init.iter().copied().collect();
        let invariants = (0..self.dice.below(3)).map(|_| self.formula(&over, 2)).collect();
        let least = if self.diverges { 0 } else { 1 };
        let measure = (0..least + self.dice.below(2)).map(|_| self.number(&over, 1)).collect();
        self.loops.push(None);
        let mut inner = init.clone();
        let mut head = vec![];
        if self.dice.chance(25) {
            let (code, end) = self.block(&mut inner, depth - 1);
            head = code;
            if !end {
                self.loops.pop();
                return (while_exiting_head(head, invariants, measure), false);
            }
        }
        let c = self.temp(&mut inner, Ty::Bool, &mut head);
        *self.loops.last_mut().unwrap() = Some(inner.clone());
        let mut within = inner.clone();
        let (body, _) = self.block(&mut within, depth - 1);
        *init = self.loops.pop().unwrap().unwrap();
        (while_(head, copy(c), invariants, measure, body), true)
    }

    fn finish(&mut self, init: &mut Known) -> Block {
        let mut out = vec![];
        let t = self.f.ret_ty().clone();
        if t == Ty::Unit {
            return vec![ret_unit()];
        }
        let v = if self.parts.contains(&t) { self.value(init, &t, &mut out) } else { copy(self.temp(init, t, &mut out)) };
        out.push(ret(v));
        out
    }
}

fn generate(name: &str, dice: &mut Dice, mixed: bool) -> Func {
    member(name, dice, mixed, 0, &[], None).0
}

/// A random function that may call `peers`, and itself if it knows its index.
/// With `loans = 1` about half of its parameters are shared loans, and with
/// `loans = 2` some are shared and some exclusive. The flag says whether it may diverge.
fn member(name: &str, dice: &mut Dice, mixed: bool, loans: usize, peers: &[Peer], own: Option<FnId>) -> (Func, bool) {
    let mut ints = [dice.pick(&TYPES), if dice.chance(50) { IntTy::U32 } else { dice.pick(&TYPES) }];
    let mut parts = vec![];
    if mixed {
        ints = [I, dice.pick(&[IntTy::Usize, IntTy::U8, IntTy::Usize])];
        let pool = [
            Ty::Struct(PAIR), Ty::Struct(NEST), Ty::Enum(COLOR), Ty::Enum(SHAPE), array(byte(), 3), array(int(), 4), array(Ty::Struct(PAIR), 2),
            option(int()), option(Ty::Struct(PAIR)), option(Ty::Enum(COLOR)), array(array(Ty::Bool, 2), 2), array(Ty::Enum(SHAPE), 2),
            array(option(byte()), 3), option(array(byte(), 2)), option(option(Ty::Bool)),
        ];
        while parts.len() < 2 {
            let t = dice.pick(&pool);
            if !parts.contains(&t) {
                parts.push(t);
            }
        }
    }
    let answer = match dice.below(6) {
        0 => Ty::Unit,
        1 => Ty::Bool,
        2 | 3 if mixed => dice.pick(&parts),
        _ => Ty::Int(ints[0]),
    };
    let mut f = FnBuilder::new(M, name, answer.clone());
    f.public();
    let modes: Vec<_> = (0..4 + parts.len()).map(|_| match loans {
        0 => V,
        1 => if dice.chance(50) { ParamMode::Ref } else { V },
        _ => match dice.below(10) { 0..=3 => ParamMode::RefMut, 4 | 5 => ParamMode::Ref, _ => V },
    }).collect();
    let mut params = vec![
        f.param("a", Ty::Int(ints[0]), modes[0]),
        f.param("b", Ty::Int(ints[0]), modes[1]),
        f.param("n", Ty::Int(ints[1]), modes[2]),
        f.param("c", Ty::Bool, modes[3]),
    ];
    params.extend(parts.iter().zip(["d", "e"]).zip(&modes[4..]).map(|((t, n), m)| f.param(n, t.clone(), *m)));
    let mut modes = modes;
    let mut strips = vec![];
    if loans > 2 {
        for name in ["s", "t"].iter().take(1 + dice.below(2)) {
            let t = dice.pick(&[int(), byte(), Ty::Bool, Ty::Struct(PAIR), array(byte(), 3), option(int()), Ty::Int(ints[0])]);
            let m = if dice.chance(60) { ParamMode::RefMut } else { ParamMode::Ref };
            strips.push(f.param(name, slice(t), m));
            modes.push(m);
        }
        params.extend(&strips);
    }
    let mut vars = vec![
        f.local_mut("x", Ty::Int(ints[0])),
        f.local_mut("y", Ty::Int(ints[1])),
        f.local_mut("x", Ty::Int(ints[0])),
        f.local_mut("go", Ty::Bool),
    ];
    vars.extend(parts.iter().zip(["p", "q"]).map(|(t, n)| f.local_mut(n, t.clone())));
    let diverges = dice.chance(30);
    if diverges {
        f.without_termination();
    }
    let changes = params.iter().zip(&modes).filter(|(_, m)| **m == ParamMode::RefMut).map(|(l, _)| *l).collect();
    let types = |ls: &[LocalId]| ls.iter().map(|l| f.ty(*l).clone()).collect();
    let me = own.map(|id| Peer { id, modes, params: types(&params), ret: answer.clone(), diverges });
    let peers = peers.iter().cloned().chain(me).filter(|g| diverges || !g.diverges).collect();
    let mut g = Gen { f, dice, ints, params: params.clone(), vars, loops: vec![], past: false, diverges, parts, peers, own, recursive: false, changes, strips };
    for _ in 0..g.dice.below(3) {
        let e = g.formula(&params, 2);
        g.f.requires(e);
    }
    g.past = true;
    for _ in 0..g.dice.below(3) {
        let mut e = g.formula(&params, 1);
        if answer != Ty::Unit && g.dice.chance(70) {
            let r = g.f.result();
            let first = match &answer {
                Ty::Bool => r,
                Ty::Int(_) => s_le(s_lift(r), g.number(&params, 1)),
                t => s_ne(r, g.literal(t)),
            };
            e = s_and(first, e);
        }
        g.f.ensures(e);
    }
    let mut init: Known = params.into_iter().collect();
    let (mut code, end) = g.block(&mut init, 3);
    if end {
        code.extend(g.finish(&mut init));
    }
    if g.recursive && !diverges {
        g.past = false;
        let measure = g.number(&g.params.clone(), 1);
        g.f.decreases(measure);
    }
    (g.f.finish(code), diverges)
}

/// Programs of a few random functions that call the earlier ones and themselves.
fn network(dice: &mut Dice, mixed: bool, loans: usize) -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let mut peers = vec![];
    for i in 0..3 + dice.below(3) {
        let id = b.reserve_fn();
        let (f, diverges) = member(&format!("c{i}"), dice, mixed && i % 2 == 0, loans, &peers, Some(id));
        let modes = f.params.iter().map(|x| x.mode).collect();
        peers.push(Peer { id, modes, params: f.params.iter().enumerate().map(|(l, _)| f.locals[l].ty.clone()).collect(), ret: f.ret.clone(), diverges });
        b.define_fn(id, f);
    }
    closed(b)
}

/// The two programs of `DataGoalCalls.lean`.
fn chain(bounded: bool) -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let among = |f: &mut FnBuilder, n, hi| {
        let at = s_lift(f.var(n));
        f.requires(s_le(s_int(0), at.clone()));
        f.requires(s_le(at, s_int(hi)));
    };
    let adds = |f: &mut FnBuilder, n, k| {
        f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(f.var(n)), s_int(k))));
    };
    let one = |x| vec![Arg::Value(copy(x))];
    let bump = b.add_fn(case("bump", int(), |f| {
        let n = f.param("n", int(), V);
        among(f, n, 100);
        adds(f, n, 1);
        let t = f.temp(int());
        vec![let_(t, bin(BinOp::Add, copy(n), cint(1, I))), ret(copy(t))]
    }));
    b.add_fn(case("twice", int(), |f| {
        let n = f.param("n", int(), V);
        if bounded {
            among(f, n, 99);
        }
        adds(f, n, 2);
        let (x, y) = (f.temp(int()), f.temp(int()));
        vec![call(Some(x), bump, one(n)), call(Some(y), bump, one(x)), ret(copy(y))]
    }));
    let down = b.reserve_fn();
    b.define_fn(down, case("down", int(), |f| {
        let n = f.param("n", int(), V);
        f.requires(s_le(s_int(0), s_lift(f.var(n))));
        f.ensures(s_eq(s_lift(f.result()), s_int(0)));
        f.decreases(s_lift(f.var(n)));
        let (c, t) = test(f, BinOp::Eq, copy(n), cint(0, I));
        let (m, x) = (f.temp(int()), f.temp(int()));
        vec![t, if_(copy(c), vec![ret(cint(0, I))], vec![]), let_(m, bin(BinOp::Sub, copy(n), cint(1, I))), call(Some(x), down, one(m)), ret(copy(x))]
    }));
    closed(b)
}

/// The program with a shared loan of `DataGoalCalls.lean`.
fn lent() -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let first = |f: &FnBuilder, q| s_lift(s_field(f.var(q), 0, int()));
    let among = |f: &mut FnBuilder, q| {
        let at = first(f, q);
        f.requires(s_le(s_int(0), at.clone()));
        f.requires(s_le(at, s_int(100)));
    };
    let peek = b.add_fn(case("peek", int(), |f| {
        let q = f.param("q", Ty::Struct(PAIR), ParamMode::Ref);
        among(f, q);
        f.ensures(s_eq(s_lift(f.result()), s_add(first(f, q), s_int(1))));
        let (x, t) = (f.temp(int()), f.temp(int()));
        vec![let_(x, load(pl_field(q, &[0]))), let_(t, bin(BinOp::Add, copy(x), cint(1, I))), ret(copy(t))]
    }));
    b.add_fn(case("both", int(), |f| {
        let q = f.param("q", Ty::Struct(PAIR), V);
        among(f, q);
        f.ensures(s_eq(s_lift(f.result()), s_add(s_add(first(f, q), first(f, q)), s_int(2))));
        let (x, y, t) = (f.temp(int()), f.temp(int()), f.temp(int()));
        let args = || vec![Arg::Shared(pl(q))];
        vec![call(Some(x), peek, args()), call(Some(y), peek, args()), let_(t, bin(BinOp::Add, copy(x), copy(y))), ret(copy(t))]
    }));
    closed(b)
}

/// Shared loans that the random programs reach rarely: parts of a place, owned
/// values, a loan passed on, and loans next to values that move.
fn loans() -> Program {
    let r = ParamMode::Ref;
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let share = |q| Arg::Shared(q);
    let look = b.add_fn(case("look", int(), |f| {
        let (n, c) = (f.param("n", int(), r), f.param("c", Ty::Bool, r));
        f.requires(s_implies(f.var(c), s_le(at(f, n), s_int(7))));
        f.ensures(s_eq(s_lift(f.result()), s_lift(s_old(f.var(n)))));
        vec![ret(copy(n))]
    }));
    let own = b.add_fn(case("weigh", int(), |f| {
        let (o, k) = (f.param("o", Ty::Struct(OWN), r), f.param("k", int(), V));
        f.requires(s_lt(s_lift(s_field(f.var(o), 1, int())), at(f, k)));
        f.ensures(s_le(s_lift(f.result()), at(f, k)));
        let t = f.temp(int());
        vec![let_(t, load(pl_field(o, &[1]))), ret(copy(t))]
    }));
    // A loan of a loan, and of its fields.
    b.add_fn(case("onward", int(), |f| {
        let (o, q) = (f.param("o", Ty::Struct(OWN), r), f.param("q", Ty::Struct(NEST), r));
        f.requires(s_lt(s_lift(s_field(f.var(o), 1, int())), s_int(50)));
        let (x, y) = (f.temp(int()), f.temp(int()));
        vec![
            call(Some(x), own, vec![share(pl(o)), Arg::Value(cint(50, I))]),
            call(Some(y), look, vec![share(pl_field(q, &[0, 0])), share(pl_field(q, &[0, 1]))]),
            ret(copy(y)),
        ]
    }));
    // The content of a box, and a value that moves beside a loan.
    let burn = b.add_fn(case("burn", int(), |f| {
        let (v, n) = (f.param("v", boxed(int()), V), f.param("n", int(), r));
        f.ensures(s_eq(s_lift(f.result()), at(f, n)));
        vec![drop_(pl(v)), ret(copy(n))]
    }));
    b.add_fn(case("content", int(), |f| {
        let (v, w, c) = (f.param("v", boxed(int()), V), f.param("w", boxed(int()), V), f.param("c", Ty::Bool, V));
        let e = f.var(c);
        f.requires(s_not(e));
        let (x, y) = (f.temp(int()), f.temp(int()));
        let inner = pl_deref(pl(w));
        vec![
            call(Some(x), look, vec![share(inner.clone()), share(pl(c))]),
            call(Some(y), burn, vec![Arg::Value(mov(v)), share(inner)]),
            drop_(pl(w)), ret(copy(y)),
        ]
    }));
    // Elements, twice the same one, and a payload in its arm.
    b.add_fn(case("elements", int(), |f| {
        let (a, i, c) = (f.param("a", array(int(), 4), V), f.param("i", Ty::Int(IntTy::Usize), V), f.param("c", array(Ty::Bool, 2), r));
        let (k, j, x) = (f.temp(Ty::Int(IntTy::Usize)), f.temp(Ty::Int(IntTy::Usize)), f.temp(int()));
        vec![
            bounds_check(k, copy(i), pl(a)), bounds_check(j, copy(i), pl(c)),
            call(Some(x), look, vec![share(pl_index(pl(a), k)), share(pl_index(pl(c), j))]),
            ret(copy(x)),
        ]
    }));
    // Recursion that lends its own parameter on.
    let walk = b.reserve_fn();
    b.define_fn(walk, case("walk", int(), |f| {
        let (q, n) = (f.param("q", Ty::Struct(PAIR), r), f.param("n", int(), V));
        f.requires(s_le(s_int(0), at(f, n)));
        f.ensures(s_eq(s_lift(f.result()), s_lift(s_field(f.var(q), 0, int()))));
        f.decreases(at(f, n));
        let (c, t) = test(f, BinOp::Eq, copy(n), cint(0, I));
        let (z, m, x) = (f.temp(int()), f.temp(int()), f.temp(int()));
        vec![
            t, let_(z, load(pl_field(q, &[0]))), if_(copy(c), vec![ret(copy(z))], vec![]), let_(m, bin(BinOp::Sub, copy(n), cint(1, I))),
            call(Some(x), walk, vec![share(pl(q)), Arg::Value(copy(m))]), ret(copy(x)),
        ]
    }));
    closed(b)
}

/// The program with exclusive loans of `DataGoalCalls.lean`.
fn grown() -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let among = |f: &mut FnBuilder, n, hi| {
        let at = s_lift(f.var(n));
        f.requires(s_le(s_int(0), at.clone()));
        f.requires(s_le(at, s_int(hi)));
    };
    let raise = b.add_fn(case("raise", Ty::Unit, |f| {
        let n = f.param("n", int(), ParamMode::RefMut);
        among(f, n, 1000);
        f.ensures(s_eq(s_lift(f.var(n)), s_add(s_old(s_lift(f.var(n))), s_int(1))));
        let t = f.temp(int());
        vec![let_(t, bin(BinOp::Add, copy(n), cint(1, I))), assign(pl(n), copy(t)), ret_unit()]
    }));
    b.add_fn(case("lifts", int(), |f| {
        let (n, x) = (f.param("n", int(), V), f.local_mut("x", int()));
        among(f, n, 100);
        f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(f.var(n)), s_int(2))));
        let args = || vec![Arg::Mut(pl(x))];
        vec![assign(pl(x), copy(n)), call(None, raise, args()), call(None, raise, args()), ret(copy(x))]
    }));
    closed(b)
}

/// The package with an exclusive slice of `DataGoalRows.lean`.
fn rows() -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let zero = || cint(0, IntTy::Usize);
    let writes = b.add_fn(case("writes", Ty::Unit, |f| {
        let (s, x) = (f.param("s", slice(int()), ParamMode::RefMut), f.param("x", int(), V));
        f.requires(s_lt(s_int(0), s_len(s_view(f.var(s)))));
        f.ensures(s_eq(s_lift(s_index(s_view(f.var(s)), s_int(0))), s_lift(f.var(x))));
        let k = f.temp(index());
        vec![bounds_check(k, zero(), pl(s)), assign(pl_index(pl(s), k), copy(x)), ret_unit()]
    }));
    b.add_fn(case("keeps", int(), |f| {
        let (n, own) = (f.param("n", int(), V), f.local_mut("own", array(int(), 4)));
        f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(f.var(n)), s_int(0))));
        let (t, k, y) = (f.temp(array(int(), 4)), f.temp(index()), f.temp(int()));
        vec![
            let_(t, Rvalue::Repeat { elem: cint(0, I), len: 4 }), assign(pl(own), copy(t)),
            call(None, writes, vec![Arg::Mut(pl(own)), Arg::Value(copy(n))]),
            bounds_check(k, zero(), pl(own)), let_(y, load(pl_index(pl(own), k))), ret(copy(y)),
        ]
    }));
    closed(b)
}

/// The last package of `DataGoalCalls.lean`: a contract that calls a
/// specification function, and an assertion.
fn stated() -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let mut f = SpecFnBuilder::new(M, "double", Ty::MathInt);
    f.public();
    let n = f.param("n", Ty::MathInt);
    let double = b.add_spec_fn(f.finish(None, s_mul(s_int(2), s_local(n, Ty::MathInt))));
    b.add_fn(case("sum", int(), |f| {
        let n = f.param("n", int(), V);
        let at = s_lift(f.var(n));
        let twice = s_call(double, vec![at.clone()], Ty::MathInt);
        f.requires(s_le(s_int(0), at.clone()));
        f.requires(s_le(at, s_int(1000)));
        f.ensures(s_eq(s_lift(f.result()), twice.clone()));
        let t = f.temp(int());
        let told = assert_(s_eq(s_lift(f.var(t)), twice));
        vec![let_(t, bin(BinOp::Add, copy(n), copy(n))), told, ret(copy(t))]
    }));
    closed(b)
}

/// Specification functions for contracts: on numbers, with a requirement, on
/// formulas, on aggregates, recursive, and without parameters.
struct Words {
    twice: SpecFnId,
    small: SpecFnId,
    both: SpecFnId,
    weigh: SpecFnId,
    first: SpecFnId,
    maybe: SpecFnId,
    base: SpecFnId,
    row: SpecFnId,
    bytes: SpecFnId,
}

fn words(b: &mut ProgramBuilder) -> Words {
    let new = |name, ret| {
        let mut f = SpecFnBuilder::new(M, name, ret);
        f.public();
        f
    };
    let at = |l, t| s_local(l, t);
    let num = |l| s_local(l, Ty::MathInt);
    let mut f = new("twice", Ty::MathInt);
    let n = f.param("n", Ty::MathInt);
    f.requires(s_lt(num(n), s_int(1000)));
    f.requires(s_le(s_int(-1000), num(n)));
    let twice = b.add_spec_fn(f.finish(None, s_mul(s_int(2), num(n))));
    let mut f = new("small", Ty::Bool);
    let n = f.param("n", Ty::MathInt);
    let small = b.add_spec_fn(f.finish(None, s_lt(num(n), s_int(9))));
    let mut f = new("both", Ty::Bool);
    let (x, y) = (f.param("x", Ty::Bool), f.param("y", Ty::Bool));
    f.requires(s_or(at(x, Ty::Bool), s_not(at(x, Ty::Bool))));
    let both = b.add_spec_fn(f.finish(None, s_and(at(x, Ty::Bool), at(y, Ty::Bool))));
    let mut f = new("weigh", int());
    let (q, k) = (f.param("q", Ty::Struct(NEST)), f.param("k", int()));
    f.requires(s_lt(s_lift(at(k, int())), s_len(s_view(s_field(at(q, Ty::Struct(NEST)), 1, array(byte(), 3))))));
    let weigh = b.add_spec_fn(f.finish(None, s_field(s_field(at(q, Ty::Struct(NEST)), 0, Ty::Struct(PAIR)), 0, int())));
    let mut f = new("first", int());
    let t = Ty::Seq(Box::new(int()));
    let q = f.param("s", t.clone());
    f.requires(s_lt(s_int(0), s_len(at(q, t.clone()))));
    let first = b.add_spec_fn(f.finish(None, s_index(at(q, t), s_int(0))));
    let mut f = new("maybe", option(byte()));
    let q = f.param("q", Ty::Struct(NEST));
    let maybe = b.add_spec_fn(f.finish(None, s_some(s_index(s_view(s_field(at(q, Ty::Struct(NEST)), 1, array(byte(), 3))), s_int(1)))));
    let f = new("base", Ty::MathInt);
    let base = b.add_spec_fn(f.finish(None, s_int(7)));
    let mut f = new("row", Ty::Seq(Box::new(Ty::MathInt)));
    let n = f.param("n", Ty::MathInt);
    let row = b.add_spec_fn(f.finish(None, s_seq(Ty::MathInt, vec![num(n), s_add(num(n), s_int(1))])));
    let mut f = new("bytes", Ty::Seq(Box::new(byte())));
    let q = f.param("q", Ty::Struct(NEST));
    let bytes = b.add_spec_fn(f.finish(None, s_view(s_field(at(q, Ty::Struct(NEST)), 1, array(byte(), 3)))));
    Words { twice, small, both, weigh, first, maybe, base, row, bytes }
}

/// Contracts that call specification functions, match, and take subranges.
fn contracts() -> Program {
    use BinOp as B;
    use SpecPattern as P;
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let w = words(&mut b);
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let twice = |e| s_call(w.twice, vec![e], Ty::MathInt);
    let small = |e| s_call(w.small, vec![e], Ty::Bool);
    // As a formula, as data and under each other. The result of a call is a
    // fact for what follows it, except behind `&&`, `||` and `==>`.
    b.add_fn(case("spoken", int(), |f| {
        let (a, c) = (f.param("a", int(), V), f.param("c", Ty::Bool, V));
        f.requires(small(at(f, a)));
        f.requires(s_call(w.both, vec![small(twice(at(f, a))), f.var(c)], Ty::Bool));
        f.requires(s_eq(s_div(s_int(5), twice(at(f, a))), s_call(w.base, vec![], Ty::MathInt)));
        f.requires(s_implies(s_lt(twice(at(f, a)), s_int(3)), s_eq(s_mod(twice(s_int(4)), at(f, a)), s_int(0))));
        f.requires(s_and(s_or(f.var(c), small(s_int(5))), s_lt(s_div(s_int(1), at(f, a)), s_int(3))));
        f.ensures(s_eq(s_call(w.both, vec![f.var(c), s_bool(true)], Ty::Bool), small(s_lift(f.result()))));
        f.ensures(s_le(s_lift(f.result()), s_old(twice(at(f, a)))));
        let t = f.temp(int());
        vec![let_(t, bin(B::AddWrap, copy(a), cint(1, I))), ret(copy(t))]
    }));
    // Sequences as results. What follows such a call knows the range of the bytes.
    b.add_fn(case("series", int(), |f| {
        let (q, a) = (f.param("q", Ty::Struct(NEST), V), f.param("a", int(), V));
        let row = |e| s_call(w.row, vec![e], Ty::Seq(Box::new(Ty::MathInt)));
        let bytes = |e| s_call(w.bytes, vec![e], Ty::Seq(Box::new(byte())));
        f.requires(s_eq(s_index(row(at(f, a)), s_int(1)), s_div(s_int(9), s_index(row(at(f, a)), s_int(0)))));
        f.requires(s_eq(s_div(s_int(5), s_lift(s_index(bytes(f.var(q)), s_int(2)))), s_len(bytes(f.var(q)))));
        f.ensures(s_eq(s_lift(f.result()), s_index(row(at(f, a)), s_int(0))));
        f.ensures(s_ne(bytes(f.var(q)), s_empty(byte())));
        vec![ret(copy(a))]
    }));
    b.add_fn(case("parts", Ty::Unit, |f| {
        let q = f.param("q", Ty::Struct(NEST), V);
        let n = f.binder("n", Ty::Int(IntTy::U8));
        f.requires(s_eq(s_lift(s_call(w.weigh, vec![f.var(q), s_mint(2, I)], int())), s_div(s_int(9), s_lift(s_call(w.weigh, vec![f.var(q), s_mint(1, I)], int())))));
        f.requires(s_eq(s_call(w.maybe, vec![f.var(q)], option(byte())), s_some(s_mint(3, IntTy::U8))));
        let some = s_match(s_call(w.maybe, vec![f.var(q)], option(byte())), vec![
            (P::Some(Some(n.clone())), s_lt(s_div(s_int(8), s_lift(s_bound(&n))), s_int(200))),
            (P::None, s_bool(false)),
        ]);
        f.ensures(some);
        vec![ret_unit()]
    }));
    // Subranges, their bounds, and a call on one.
    b.add_fn(case("ranges", int(), |f| {
        let (a, i) = (f.param("a", array(int(), 4), V), f.param("i", int(), V));
        let i_ = |f: &FnBuilder| at(f, i);
        f.requires(s_and(s_le(s_int(0), i_(f)), s_lt(i_(f), s_int(3))));
        f.requires(s_eq(s_len(s_subrange(s_view(f.var(a)), i_(f), s_int(4))), s_sub(s_int(4), i_(f))));
        f.requires(s_eq(s_lift(s_index(s_subrange(s_subrange(s_view(f.var(a)), i_(f), s_int(4)), s_int(0), s_int(1)), s_int(0))), s_int(5)));
        f.ensures(s_eq(f.result(), s_call(w.first, vec![s_subrange(s_view(f.var(a)), i_(f), s_add(i_(f), s_int(1)))], int())));
        vec![ret(cint(5, I))]
    }));
    // Matches on numbers and `Bool`, with and without a wildcard, as formula and as data.
    b.add_fn(case("numbers", int(), |f| {
        let (a, c) = (f.param("a", int(), V), f.param("c", Ty::Bool, V));
        let int_ = |n: &str| P::Int(n.into());
        f.requires(s_match(f.var(a), vec![(int_("0"), s_bool(true)), (int_("-3"), f.var(c)), (P::Wildcard, s_lt(s_div(s_int(9), at(f, a)), s_int(4)))]));
        f.requires(s_le(s_match(at(f, a), vec![(int_("5"), s_div(s_int(1), at(f, a))), (P::Wildcard, at(f, a))]), s_int(9)));
        f.requires(s_match(f.var(c), vec![(P::Bool(true), s_lt(at(f, a), s_int(8))), (P::Bool(false), s_lt(s_div(s_int(3), at(f, a)), s_int(8)))]));
        f.requires(s_match(f.var(c), vec![(P::Bool(false), s_bool(true)), (P::Wildcard, s_lt(at(f, a), s_int(8)))]));
        f.requires(s_eq(s_match(small(at(f, a)), vec![(P::Bool(false), s_int(1)), (P::Bool(true), s_div(s_int(2), at(f, a)))]), s_int(1)));
        f.requires(s_match(f.var(a), vec![(P::Wildcard, small(at(f, a)))]));
        f.ensures(s_eq(s_match(f.result(), vec![(int_("1"), f.var(c)), (int_("2"), small(at(f, a))), (P::Wildcard, s_bool(true))]), s_bool(true)));
        vec![ret(copy(a))]
    }));
    // Matches on `Option` and an enum without payloads are those of Lean.
    b.add_fn(case("choices", Ty::Unit, |f| {
        let (o, z) = (f.param("o", option(Ty::Struct(PAIR)), V), f.param("z", Ty::Enum(COLOR), V));
        let x = f.binder("x", Ty::Struct(PAIR));
        let part = |b: &Binder| s_lift(s_field(s_bound(b), 0, int()));
        f.requires(s_match(f.var(o), vec![(P::None, s_bool(true)), (P::Some(Some(x.clone())), s_lt(s_div(s_int(7), part(&x)), s_int(2)))]));
        f.requires(s_match(f.var(o), vec![(P::Some(None), small(s_int(1))), (P::Wildcard, s_eq(s_div(s_int(1), s_int(1)), s_int(1)))]));
        f.requires(s_match(f.var(z), vec![(P::Variant(0), s_bool(true)), (P::Variant(2), small(s_int(2))), (P::Variant(1), s_eq(s_div(s_int(1), s_int(1)), s_int(1)))]));
        f.requires(s_eq(s_match(f.var(z), vec![(P::Variant(1), s_variant(COLOR, 2)), (P::Wildcard, f.var(z))]), s_variant(COLOR, 0)));
        let v = f.binder("v", Ty::Struct(PAIR));
        let u = f.binder("u", Ty::Bool);
        let deep = s_match(f.var(o), vec![
            (P::Some(Some(v.clone())), s_match(s_some(s_field(s_bound(&v), 1, Ty::Bool)), vec![(P::None, s_bool(false)), (P::Some(Some(u.clone())), s_or(s_bound(&u), s_lt(part(&v), s_int(1))))])),
            (P::None, s_bool(true)),
        ]);
        f.ensures(deep);
        vec![ret_unit()]
    }));
    b.add_fn(case("moved", Ty::Unit, |f| {
        let o = f.param("o", option(Ty::Struct(OWN)), V);
        let y = f.binder("y", Ty::Struct(OWN));
        f.requires(s_eq(s_match(f.var(o), vec![(P::Some(Some(y.clone())), s_div(s_int(8), s_lift(s_field(s_bound(&y), 1, int())))), (P::None, s_int(4))]), s_int(4)));
        vec![drop_(pl(o)), ret_unit()]
    }));
    // An enum with payloads is a tree of tests on its tag.
    b.add_fn(case("shapes", int(), |f| {
        let s = f.param("s", Ty::Enum(SHAPE), V);
        let (l, r, k) = (f.binder("l", int()), f.binder("r", int()), f.binder("k", byte()));
        let (q, o) = (f.binder("q", Ty::Struct(PAIR)), f.binder("o", option(byte())));
        f.requires(s_match(f.var(s), vec![
            (P::Variant(0), s_bool(true)),
            (P::Bind { variant: 1, binders: vec![Some(l.clone())] }, s_lt(s_lift(s_bound(&l)), s_div(s_int(9), s_lift(s_bound(&l))))),
            (P::Bind { variant: 2, binders: vec![Some(r.clone()), Some(k.clone())] }, s_lt(s_lift(s_bound(&r)), s_mod(s_int(9), s_lift(s_bound(&k))))),
            (P::Bind { variant: 3, binders: vec![Some(q.clone()), Some(o.clone())] }, s_match(s_bound(&o), vec![(P::None, s_field(s_bound(&q), 1, Ty::Bool)), (P::Some(None), s_eq(s_div(s_int(1), s_int(1)), s_int(1)))])),
        ]));
        let h = f.binder("h", byte());
        f.ensures(s_eq(s_lift(f.result()), s_match(f.var(s), vec![(P::Bind { variant: 2, binders: vec![None, Some(h.clone())] }, s_lift(s_bound(&h))), (P::Wildcard, s_int(0))])));
        f.ensures(s_eq(s_match(f.var(s), vec![(P::Variant(1), f.result()), (P::Wildcard, s_mint(3, I))]), f.result()));
        vec![ret(cint(0, I))]
    }));
    // Assertions are claims, and facts for what follows them.
    b.add_fn(case("asserted", int(), |f| {
        let a = f.param("a", int(), V);
        let (x, c, r) = (f.local_mut("x", int()), f.temp(Ty::Bool), f.temp(int()));
        f.requires(small(at(f, a)));
        f.ensures(s_lt(s_lift(f.result()), s_int(4)));
        vec![
            assign(pl(x), copy(a)),
            assert_(s_eq(at(f, x), s_lift(s_old(f.var(a))))),
            assert_(s_implies(s_lt(s_int(0), at(f, x)), s_lt(s_div(s_int(9), at(f, x)), s_int(10)))),
            let_(c, bin(B::Lt, copy(x), cint(3, I))),
            if_(copy(c), vec![assert_(small(at(f, x))), assign(pl(x), cint(3, I))], vec![assert_(s_not(s_lt(at(f, x), s_int(3))))]),
            assert_(s_le(s_int(3), at(f, x))),
            let_(r, bin(B::Div, cint(9, I), copy(x))),
            ret(copy(r)),
        ]
    }));
    // In a loop, under quantifiers, in a measure and at a call.
    let step = b.add_fn(case("step", int(), |f| {
        let n = f.param("n", int(), V);
        f.requires(small(at(f, n)));
        f.ensures(s_eq(s_lift(f.result()), s_match(f.var(n), vec![(P::Int("8".into()), s_int(8)), (P::Wildcard, s_add(at(f, n), s_int(1)))])));
        let t = f.temp(int());
        vec![let_(t, bin(B::AddWrap, copy(n), cint(1, I))), ret(copy(t))]
    }));
    b.add_fn(case("around", int(), |f| {
        let a = f.param("a", int(), V);
        let (i, c, r) = (f.local_mut("i", int()), f.temp(Ty::Bool), f.temp(int()));
        let end = twice(at(f, a));
        let j = f.range_binder("j", s_int(0), end);
        f.requires(s_forall(vec![j.clone()], s_or(small(s_bound(&j)), s_lt(twice(s_bound(&j)), s_int(50)))));
        f.ensures(small(s_lift(f.result())));
        let inv = s_and(s_le(s_int(0), at(f, i)), small(at(f, i)));
        let low = s_match(f.var(i), vec![(P::Int("9".into()), s_bool(false)), (P::Wildcard, s_bool(true))]);
        let left = s_sub(twice(s_int(9)), twice(at(f, i)));
        vec![
            assign(pl(i), cint(0, I)),
            while_(vec![let_(c, bin(B::Lt, copy(i), cint(8, I)))], copy(c), vec![inv, low], vec![left], vec![
                call(Some(r), step, vec![Arg::Value(copy(i))]),
                assign(pl(i), copy(r)),
            ]),
            ret(copy(i)),
        ]
    }));
    let mut main = FnBuilder::new(M, "main", Ty::Unit);
    main.public();
    let entry = b.add_fn(main.finish(vec![ret_unit()]));
    b.set_entry(entry);
    b.finish()
}

/// Whether an expression has a binder.
fn bound(e: &Spec) -> bool {
    format!("{e:?}").contains("Binder")
}

/// Puts calls, matches and subranges into the contracts of a random function,
/// and assertions between its statements.
struct Speech<'a> {
    dice: &'a mut Dice,
    words: Words,
    bound: u32,
}

impl Speech<'_> {
    fn binder(&mut self, ty: Ty) -> Binder {
        self.bound += 1;
        Binder { id: BoundId(self.bound), name: "z".into(), ty, range: None }
    }
    fn spec(&mut self, e: &mut Spec) {
        use SpecKind as K;
        match &mut e.kind {
            K::Old(a) | K::Not(a) | K::Neg(a) | K::Lift(a) => self.spec(a),
            K::Binary(_, a, b) | K::Let(_, a, b) => {
                self.spec(a);
                self.spec(b);
            }
            K::If(c, a, b) => {
                self.spec(c);
                self.spec(a);
                self.spec(b);
            }
            K::Forall(_, a) | K::Exists(_, a) => self.spec(a),
            _ => {}
        }
        if self.dice.chance(14) {
            let old = e.clone();
            *e = self.dress(old);
        }
    }
    fn dress(&mut self, e: Spec) -> Spec {
        use SpecPattern as P;
        // A second copy. A binder occurs once in a function, so an expression
        // with one is not repeated.
        let twin = match &e.ty {
            Ty::Bool if bound(&e) => s_bool(true),
            Ty::MathInt if bound(&e) => s_int(5),
            Ty::Int(t) if bound(&e) => s_mint(5, *t),
            _ => e.clone(),
        };
        let number = |n: i128| P::Int(n.to_string());
        let ty = e.ty.clone();
        let near = self.dice.below(5) as i128 - 1;
        match ty.clone() {
            Ty::Bool => match self.dice.below(6) {
                0 => s_call(self.words.both, vec![twin, s_not(e)], Ty::Bool),
                1 => s_and(s_call(self.words.small, vec![s_int(near)], Ty::Bool), e),
                2 => s_match(twin, vec![(P::Bool(true), s_bool(near > 0)), (P::Bool(false), e)]),
                3 => {
                    let b = self.binder(Ty::Bool);
                    s_match(s_some(twin), vec![(P::None, e), (P::Some(Some(b.clone())), s_not(s_bound(&b)))])
                }
                4 => s_match(s_variant(COLOR, near.unsigned_abs() as u32 % 3), vec![(P::Variant(1), twin), (P::Wildcard, s_not(e))]),
                _ => s_match(s_mint(near, I), vec![(number(0), twin), (P::Wildcard, e)]),
            },
            Ty::MathInt => match self.dice.below(8) {
                0 => s_call(self.words.twice, vec![e], Ty::MathInt),
                1 => s_add(e, s_call(self.words.base, vec![], Ty::MathInt)),
                2 => s_match(twin, vec![(number(near), s_int(near)), (P::Wildcard, e)]),
                3 => {
                    let b = self.binder(Ty::MathInt);
                    s_match(s_some(e), vec![(P::Some(Some(b.clone())), s_sub(s_bound(&b), s_int(1))), (P::None, s_int(0))])
                }
                4 => {
                    let row = s_seq(Ty::MathInt, vec![twin, s_int(3), e]);
                    s_index(s_subrange(row, s_int(near.abs()), s_int(3)), s_int(0))
                }
                5 => {
                    let b = self.binder(int());
                    let mut shape = s_variant(SHAPE, 1);
                    shape.kind = SpecKind::Variant(SHAPE, 1, vec![s_mint(near, I)]);
                    s_match(shape, vec![(P::Bind { variant: 1, binders: vec![Some(b.clone())] }, s_lift(s_bound(&b))), (P::Wildcard, e)])
                }
                6 => s_index(s_call(self.words.row, vec![e], Ty::Seq(Box::new(Ty::MathInt))), s_int(near.abs())),
                _ => s_if(s_call(self.words.small, vec![twin], Ty::Bool), e, s_int(9)),
            },
            Ty::Int(t) if near > 0 => s_match(twin, vec![(number(near), s_mint(near, t)), (P::Wildcard, e)]),
            _ => e,
        }
    }
    fn block(&mut self, b: &mut Block, told: &[Spec]) {
        for mut s in std::mem::take(b) {
            // An assertion about the parameters, now or on entry.
            if !told.is_empty() && self.dice.chance(12) {
                let mut e = self.dice.pick(told);
                if self.dice.chance(30) {
                    e = s_old(e);
                }
                self.spec(&mut e);
                b.push(assert_(e));
            }
            match &mut s.kind {
                StmtKind::If { then_block, else_block, .. } => {
                    self.block(then_block, told);
                    self.block(else_block, told);
                }
                StmtKind::While { head, invariants, body, .. } => {
                    self.block(head, told);
                    invariants.iter_mut().for_each(|c| self.spec(&mut c.prop));
                    self.block(body, told);
                }
                StmtKind::Switch { arms, .. } => arms.iter_mut().for_each(|a| self.block(&mut a.body, told)),
                _ => {}
            }
            b.push(s);
        }
    }
    fn function(&mut self, f: &mut Func) {
        // A binder occurs once in a function, so only clauses without one are repeated.
        let told: Vec<_> = f.requires.iter().filter(|c| !bound(&c.prop)).map(|c| c.prop.clone()).collect();
        f.requires.iter_mut().chain(&mut f.ensures).for_each(|c| self.spec(&mut c.prop));
        if let Some(b) = &mut f.body {
            self.block(b, &told);
            number_sites(b);
        }
    }
}

/// Exclusive loans that the random programs reach rarely: owned values, parts
/// of a place, a loan passed on, loans next to values that move, in loops and
/// in recursion.
fn changes() -> Program {
    use BinOp as B;
    let m = ParamMode::RefMut;
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let give = |q| Arg::Mut(q);
    let first = |f: &FnBuilder, o| s_lift(s_field(f.var(o), 1, int()));
    let raise = b.add_fn(case("raise", Ty::Unit, |f| {
        let n = f.param("n", int(), m);
        f.requires(s_lt(at(f, n), s_int(100)));
        f.ensures(s_eq(at(f, n), s_add(s_lift(s_old(f.var(n))), s_int(1))));
        let t = f.temp(int());
        vec![let_(t, bin(B::Add, copy(n), cint(1, I))), assign(pl(n), copy(t)), ret_unit()]
    }));
    // The result and the old values, for two loans in one call.
    let swap = b.add_fn(case("swap", int(), |f| {
        let (x, k, y) = (f.param("x", int(), m), f.param("k", int(), ParamMode::Ref), f.param("y", int(), m));
        f.ensures(s_and(s_eq(at(f, x), s_lift(s_old(f.var(y)))), s_eq(at(f, y), s_lift(s_old(f.var(x))))));
        f.ensures(s_eq(s_lift(f.result()), at(f, k)));
        let (t, u) = (f.temp(int()), f.temp(int()));
        vec![let_(t, load(pl(x))), let_(u, load(pl(y))), assign(pl(x), copy(u)), assign(pl(y), copy(t)), ret(copy(k))]
    }));
    // An array keeps its length.
    let store = b.add_fn(case("store", Ty::Unit, |f| {
        let (a, k) = (f.param("a", array(int(), 4), m), f.param("k", int(), V));
        f.ensures(s_eq(s_lift(s_index(s_view(f.var(a)), s_int(2))), at(f, k)));
        f.ensures(s_eq(s_len(s_view(f.var(a))), s_len(s_view(s_old(f.var(a))))));
        let i = f.temp(index());
        vec![bounds_check(i, cint(2, IntTy::Usize), pl(a)), assign(pl_index(pl(a), i), copy(k)), ret_unit()]
    }));
    // An owned value whose box is replaced, and one that is lent on by parts.
    let own = b.add_fn(case("weigh", int(), |f| {
        let (o, k) = (f.param("o", Ty::Struct(OWN), m), f.param("k", int(), V));
        f.requires(s_lt(first(f, o), at(f, k)));
        f.ensures(s_le(first(f, o), at(f, k)));
        f.ensures(s_eq(s_lift(f.result()), s_old(first(f, o))));
        let t = f.temp(int());
        vec![let_(t, load(pl_field(o, &[1]))), assign(pl_field(o, &[1]), copy(k)), assign(pl_deref(pl_field(o, &[0])), copy(t)), ret(copy(t))]
    }));
    b.add_fn(case("onward", int(), |f| {
        let (o, q) = (f.param("o", Ty::Struct(OWN), m), f.param("q", Ty::Struct(NEST), m));
        f.requires(s_lt(first(f, o), s_int(50)));
        f.ensures(s_le(first(f, o), s_int(100)));
        let (x, y) = (f.temp(int()), f.temp(int()));
        vec![
            call(Some(x), own, vec![give(pl(o)), Arg::Value(cint(50, I))]),
            call(None, raise, vec![give(pl_field(o, &[1]))]),
            call(Some(y), swap, vec![give(pl_field(q, &[0, 0])), Arg::Shared(pl(x)), give(pl_deref(pl_field(o, &[0])))]),
            ret(copy(y)),
        ]
    }));
    // The content of a box, and a value that moves beside a loan.
    let burn = b.add_fn(case("burn", Ty::Unit, |f| {
        let (v, n, k) = (f.param("v", boxed(int()), V), f.param("n", int(), m), f.param("k", int(), V));
        f.ensures(s_eq(at(f, n), at(f, k)));
        vec![assign(pl(n), copy(k)), drop_(pl(v)), ret_unit()]
    }));
    b.add_fn(case("content", int(), |f| {
        let (v, c, w) = (f.param("v", boxed(int()), V), f.param("c", boxed(int()), V), f.local_mut("w", boxed(int())));
        let x = f.temp(int());
        f.ensures(s_eq(s_lift(f.result()), s_int(4)));
        vec![
            assign(pl(w), mov(c)), call(None, burn, vec![Arg::Value(mov(v)), give(pl_deref(pl(w))), Arg::Value(cint(4, I))]),
            let_(x, load(pl_deref(pl(w)))), drop_(pl(w)), ret(copy(x)),
        ]
    }));
    // Elements of a field, a payload in its arm, and a whole array.
    b.add_fn(case("elements", int(), |f| {
        let (i, n) = (f.param("i", Ty::Int(IntTy::Usize), V), f.param("n", int(), V));
        let (a, o) = (f.local_mut("a", array(int(), 4)), f.local_mut("o", option(int())));
        let (k, j, x, r, s) = (f.temp(index()), f.temp(index()), f.temp(int()), f.temp(array(int(), 4)), f.temp(option(int())));
        f.requires(s_lt(at(f, n), s_int(9)));
        vec![
            let_(r, Rvalue::Repeat { elem: copy(n), len: 4 }), assign(pl(a), copy(r)),
            let_(s, Rvalue::Some(copy(n))), assign(pl(o), copy(s)),
            bounds_check(k, copy(i), pl(a)), call(None, raise, vec![give(pl_index(pl(a), k))]),
            variant_check(pl(o), 1), call(None, raise, vec![give(pl_payload(pl(o), 1, 0))]),
            call(None, store, vec![give(pl(a)), Arg::Value(copy(n))]),
            bounds_check(j, copy(i), pl(a)), let_(x, load(pl_index(pl(a), j))), ret(copy(x)),
        ]
    }));
    // A loop whose body lends a variable that its invariant names.
    b.add_fn(case("rounds", int(), |f| {
        let (n, i) = (f.param("n", int(), V), f.local_mut("i", int()));
        f.requires(s_and(s_le(s_int(0), at(f, n)), s_le(at(f, n), s_int(50))));
        f.ensures(s_eq(s_lift(f.result()), at(f, n)));
        let (go, first) = test(f, B::Lt, copy(i), copy(n));
        let row = vec![s_le(s_int(0), at(f, i)), s_le(at(f, i), at(f, n))];
        let body = vec![call(None, raise, vec![give(pl(i))])];
        vec![assign(pl(i), cint(0, I)), while_(vec![first], copy(go), row, vec![s_sub(at(f, n), at(f, i))], body), ret(copy(i))]
    }));
    // Recursion that lends its own exclusive parameter on.
    let climb = b.reserve_fn();
    b.define_fn(climb, case("climb", Ty::Unit, |f| {
        let (x, n) = (f.param("x", int(), m), f.param("n", int(), V));
        f.requires(s_and(s_le(s_int(0), at(f, n)), s_le(s_add(at(f, x), at(f, n)), s_int(100))));
        f.ensures(s_eq(at(f, x), s_add(s_lift(s_old(f.var(x))), at(f, n))));
        f.decreases(at(f, n));
        let (c, t) = test(f, B::Eq, copy(n), cint(0, I));
        let k = f.temp(int());
        vec![
            t, if_(copy(c), vec![ret_unit()], vec![]), call(None, raise, vec![give(pl(x))]), let_(k, bin(B::Sub, copy(n), cint(1, I))),
            call(None, climb, vec![give(pl(x)), Arg::Value(copy(k))]), ret_unit(),
        ]
    }));
    closed(b)
}

/// Slices: loans of slices, of arrays and of fields, element writes in branches
/// and loops, recursion, and the lengths that a call keeps. A package without
/// anything of version 0.2, such as a payload check, has smaller limits.
fn slices(wide: bool) -> Program {
    use BinOp as B;
    let (r, m) = (ParamMode::Ref, ParamMode::RefMut);
    let mut b = ProgramBuilder::new("goals");
    let pair = Ty::Struct(b.add_struct(M, "Pair", &[("a", int()), ("b", Ty::Bool)], true));
    let rows = Ty::Struct(b.add_struct(M, "Rows", &[("xs", array(int(), 4)), ("n", int())], true));
    if wide {
        b.add_struct(M, "Own", &[("v", boxed(int()))], false);
    }
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let len = |f: &FnBuilder, l| s_len(s_view(f.var(l)));
    let was = |f: &FnBuilder, l| s_len(s_view(s_old(f.var(l))));
    let cell = |f: &FnBuilder, l, i| s_lift(s_index(s_view(f.var(l)), i));
    let z = |n| cint(n, IntTy::Usize);
    let head = b.add_fn(case("head", int(), |f| {
        let (s, i) = (f.param("s", slice(int()), r), f.param("i", index(), V));
        f.requires(s_lt(at(f, i), len(f, s)));
        f.ensures(s_eq(s_lift(f.result()), cell(f, s, at(f, i))));
        let (k, x) = (f.temp(index()), f.temp(int()));
        vec![bounds_check(k, copy(i), pl(s)), let_(x, load(pl_index(pl(s), k))), ret(copy(x))]
    }));
    let count = b.add_fn(case("count", index(), |f| {
        let s = f.param("s", slice(byte()), r);
        f.ensures(s_eq(s_lift(f.result()), len(f, s)));
        f.ensures(s_eq(s_div(s_int(6), s_int(2)), s_int(3)));
        let n = f.temp(index());
        vec![let_(n, Rvalue::Len(pl(s))), ret(copy(n))]
    }));
    // The body may drop what the contract does not say: a call only keeps lengths.
    let put = b.add_fn(case("put", Ty::Unit, |f| {
        let (s, i, x) = (f.param("s", slice(int()), m), f.param("i", index(), V), f.param("x", int(), V));
        f.requires(s_lt(at(f, i), len(f, s)));
        f.ensures(s_eq(cell(f, s, at(f, i)), at(f, x)));
        let k = f.temp(index());
        vec![bounds_check(k, copy(i), pl(s)), assign(pl_index(pl(s), k), copy(x)), ret_unit()]
    }));
    b.add_fn(case("fill", Ty::Unit, |f| {
        let (s, x, i) = (f.param("s", slice(int()), m), f.param("x", int(), V), f.local_mut("i", index()));
        let (end, near) = (len(f, s), at(f, i));
        let open = f.range_binder("k", s_int(0), end);
        let all = s_eq(cell(f, s, s_bound(&open)), at(f, x));
        f.ensures(s_forall(vec![open], all));
        f.ensures(s_eq(len(f, s), was(f, s)));
        let done = f.range_binder("j", s_int(0), near);
        let some = s_eq(cell(f, s, s_bound(&done)), at(f, x));
        let (n, k) = (f.temp(index()), f.temp(index()));
        let (go, first) = test(f, B::Lt, copy(i), copy(n));
        let row = vec![s_le(at(f, i), len(f, s)), s_forall(vec![done], some)];
        let mut body = vec![bounds_check(k, copy(i), pl(s)), assign(pl_index(pl(s), k), copy(x))];
        body.extend(step(f, i, B::Add, copy(i), z(1)));
        let measure = vec![s_sub(len(f, s), at(f, i))];
        vec![assign(pl(i), z(0)), while_(vec![let_(n, Rvalue::Len(pl(s))), first], copy(go), row, measure, body), ret_unit()]
    }));
    // A slice on, a whole array, a field of a loan, and a shared look at each.
    b.add_fn(case("onward", int(), |f| {
        let (s, q, a) = (f.param("s", slice(int()), m), f.param("q", rows.clone(), m), f.param("a", array(int(), 3), r));
        let own = f.local_mut("own", array(int(), 4));
        f.requires(s_lt(s_int(2), len(f, s)));
        f.ensures(s_eq(len(f, s), was(f, s)));
        f.ensures(s_lt(s_lift(f.result()), s_add(cell(f, s, s_int(0)), s_int(1))));
        let (x, y, u, v, t) = (f.temp(int()), f.temp(int()), f.temp(int()), f.temp(int()), f.temp(array(int(), 4)));
        let args = |q, i, x| vec![Arg::Mut(q), Arg::Value(z(i)), Arg::Value(cint(x, I))];
        let look = |q, i| vec![Arg::Shared(q), Arg::Value(z(i))];
        vec![
            let_(t, Rvalue::Repeat { elem: cint(9, I), len: 4 }), assign(pl(own), copy(t)),
            call(None, put, args(pl(s), 1, 5)), call(None, put, args(pl_field(q, &[0]), 2, 7)), call(None, put, args(pl(own), 3, 8)),
            call(Some(x), head, look(pl(a), 2)), call(Some(y), head, look(pl(s), 0)), call(Some(u), head, look(pl_field(q, &[0]), 2)),
            call(Some(v), head, look(pl(own), 3)), ret(copy(y)),
        ]
    }));
    // A write in one of two branches, and one in an arm.
    b.add_fn(case("clip", int(), |f| {
        let (s, i, c) = (f.param("s", slice(int()), m), f.param("i", index(), V), f.param("c", Ty::Bool, V));
        f.ensures(s_implies(f.var(c), s_eq(s_lift(f.result()), s_int(0))));
        let (k, j, x) = (f.temp(index()), f.temp(index()), f.temp(int()));
        vec![
            bounds_check(k, copy(i), pl(s)), if_(copy(c), vec![assign(pl_index(pl(s), k), cint(0, I))], vec![]),
            switch(copy(c), vec![(Pattern::Bool(true), vec![]), (Pattern::Wildcard, vec![assign(pl_index(pl(s), k), cint(3, I))])]),
            bounds_check(j, copy(i), pl(s)), let_(x, load(pl_index(pl(s), j))), ret(copy(x)),
        ]
    }));
    // Two slices in one loop, one of them read.
    b.add_fn(case("copies", Ty::Unit, |f| {
        let (s, t, i) = (f.param("s", slice(pair.clone()), m), f.param("t", slice(pair.clone()), r), f.local_mut("i", index()));
        f.requires(s_eq(len(f, s), len(f, t)));
        f.ensures(s_eq(s_view(f.var(s)), s_view(f.var(t))));
        let (n, k, j, x) = (f.temp(index()), f.temp(index()), f.temp(index()), f.temp(pair.clone()));
        let (go, first) = test(f, B::Lt, copy(i), copy(n));
        let row = vec![s_le(at(f, i), len(f, s)), s_eq(len(f, s), len(f, t))];
        let mut body = vec![bounds_check(k, copy(i), pl(s)), bounds_check(j, copy(i), pl(t)), let_(x, load(pl_index(pl(t), j))), assign(pl_index(pl(s), k), copy(x))];
        body.extend(step(f, i, B::Add, copy(i), z(1)));
        let measure = vec![s_sub(len(f, t), at(f, i))];
        vec![assign(pl(i), z(0)), let_(n, Rvalue::Len(pl(s))), while_(vec![first], copy(go), row, measure, body), ret_unit()]
    }));
    // Bytes have their own limit, and exchange lends two slices at once.
    let mix = b.add_fn(case("mix", index(), |f| {
        let (s, t) = (f.param("s", slice(byte()), m), f.param("t", slice(byte()), m));
        f.ensures(s_eq(s_lift(f.result()), s_add(len(f, s), s_int(0))));
        f.ensures(s_eq(len(f, t), was(f, t)));
        let (x, k) = (f.temp(index()), f.temp(index()));
        vec![call(Some(x), count, vec![Arg::Shared(pl(s))]), bounds_check(k, z(0), pl(t)), assign(pl_index(pl(t), k), cint(1, IntTy::U8)), ret(copy(x))]
    }));
    b.add_fn(case("mixes", index(), |f| {
        let (s, t) = (f.param("s", slice(byte()), m), f.param("t", array(byte(), 6), m));
        f.ensures(s_eq(s_lift(f.result()), s_add(len(f, s), len(f, t))));
        let (x, y, u) = (f.temp(index()), f.temp(index()), f.temp(index()));
        let args = |a, b| vec![Arg::Mut(a), Arg::Mut(b)];
        vec![call(Some(x), mix, args(pl(s), pl(t))), call(Some(y), mix, args(pl(t), pl(s))), let_(u, bin(B::Add, copy(x), copy(y))), ret(copy(u))]
    }));
    // Rows of rows, a part of an element, and an element that is itself lent.
    b.add_fn(case("grid", byte(), |f| {
        let (s, i) = (f.param("s", slice(array(byte(), 3)), m), f.param("i", index(), V));
        f.requires(s_lt(at(f, i), len(f, s)));
        f.ensures(s_eq(s_lift(f.result()), s_int(4)));
        let (k, j, x, n) = (f.temp(index()), f.temp(index()), f.temp(byte()), f.temp(index()));
        let inner = pl_index(pl_index(pl(s), k), j);
        vec![
            bounds_check(k, copy(i), pl(s)), bounds_check(j, z(2), pl_index(pl(s), k)), assign(inner.clone(), cint(4, IntTy::U8)),
            call(Some(n), count, vec![Arg::Shared(pl_index(pl(s), k))]), let_(x, load(inner)), ret(copy(x)),
        ]
    }));
    let marks = |f: &mut FnBuilder| {
        let (s, t) = (f.param("s", slice(pair.clone()), m), f.param("t", slice(option(int())), r));
        f.requires(s_and(s_lt(s_int(1), len(f, s)), s_lt(s_int(1), len(f, t))));
        f.ensures(s_eq(s_field(s_index(s_view(f.var(s)), s_int(1)), 1, Ty::Bool), f.result()));
        let (k, j, x, q) = (f.temp(index()), f.temp(index()), f.temp(int()), f.temp(Ty::Bool));
        let mark = |i| Place { local: s, proj: vec![Proj::Index(k), Proj::Field(i)] };
        vec![
            bounds_check(k, z(1), pl(s)), bounds_check(j, z(0), pl(t)), variant_check(pl_index(pl(t), j), 1),
            let_(x, load(pl_payload(pl_index(pl(t), j), 1, 0))), assign(mark(0), copy(x)), assign(mark(1), cbool(true)), let_(q, load(mark(1))), ret(copy(q)),
        ]
    };
    if wide {
        b.add_fn(case("marks", Ty::Bool, marks));
    }
    // A call that lends the slice in a loop. The invariants name it.
    b.add_fn(case("rounds", Ty::Unit, |f| {
        let (s, i) = (f.param("s", slice(int()), m), f.local_mut("i", index()));
        f.requires(s_le(s_int(3), len(f, s)));
        f.ensures(s_eq(len(f, s), was(f, s)));
        let (go, first) = test(f, B::Lt, copy(i), z(3));
        let row = vec![s_le(at(f, i), s_int(3)), s_eq(len(f, s), was(f, s))];
        let mut body = vec![call(None, put, vec![Arg::Mut(pl(s)), Arg::Value(copy(i)), Arg::Value(cint(1, I))])];
        body.extend(step(f, i, B::Add, copy(i), z(1)));
        vec![assign(pl(i), z(0)), while_(vec![first], copy(go), row, vec![s_sub(s_int(3), at(f, i))], body), ret_unit()]
    }));
    // Recursion with a measure that names the length, shared and exclusive.
    for (name, mode) in [("walk", r), ("wipe", m)] {
        let own = b.reserve_fn();
        b.define_fn(own, case(name, index(), |f| {
            let (s, i) = (f.param("s", slice(int()), mode), f.param("i", index(), V));
            f.requires(s_le(at(f, i), len(f, s)));
            f.ensures(s_eq(s_lift(f.result()), len(f, s)));
            f.decreases(s_sub(len(f, s), at(f, i)));
            let (n, k, j, x) = (f.temp(index()), f.temp(index()), f.temp(index()), f.temp(index()));
            let (c, t) = test(f, B::Eq, copy(i), copy(n));
            let (write, lent) = if mode == m { (vec![assign(pl_index(pl(s), k), cint(0, I))], Arg::Mut(pl(s))) } else { (vec![], Arg::Shared(pl(s))) };
            let mut code = vec![let_(n, Rvalue::Len(pl(s))), t, if_(copy(c), vec![ret(copy(n))], vec![]), bounds_check(k, copy(i), pl(s))];
            code.extend(write);
            code.extend([let_(j, bin(B::Add, copy(i), z(1))), call(Some(x), own, vec![lent, Arg::Value(copy(j))]), ret(copy(x))]);
            code
        }));
    }
    closed(b)
}

/// Small packages with a slice and one more construct each. The largest length
/// of a slice depends on whether any part of the package is of version 0.2.
fn limits() -> Vec<Program> {
    type Add = Box<dyn Fn(&mut ProgramBuilder)>;
    let shape = |b: &mut ProgramBuilder| Ty::Enum(b.add_payload_enum(M, "Shape", &[("Dot", vec![]), ("Line", vec![int()])]));
    let plain = |ty: Ty| -> Add { Box::new(move |b| { b.add_fn(case("other", Ty::Unit, |f| { f.param("x", ty.clone(), V); vec![ret_unit()] })); }) };
    let made = |ty: Ty, rv: Rvalue| -> Add { Box::new(move |b| { b.add_fn(case("other", ty.clone(), |f| { let t = f.temp(ty.clone()); vec![let_(t, rv.clone()), ret(copy(t))] })); }) };
    let says = |ty: Ty, make: fn(&mut FnBuilder, LocalId) -> Spec| -> Add {
        Box::new(move |b| { b.add_fn(case("other", Ty::Unit, |f| { let x = f.param("x", ty.clone(), V); let e = make(f, x); f.requires(e); vec![ret_unit()] })); })
    };
    let round = |leave: Stmt| -> Add {
        Box::new(move |b| {
            b.add_fn(case("other", Ty::Unit, |f| {
                let c = f.param("c", Ty::Bool, V);
                let (go, first) = test(f, BinOp::Lt, cint(1, I), cint(0, I));
                vec![while_(vec![first], copy(go), vec![], vec![s_int(1)], vec![if_(copy(c), vec![leave.clone()], vec![])]), ret_unit()]
            }));
        })
    };
    let adds: Vec<Add> = vec![
        Box::new(|_| {}),
        plain(Ty::Int(IntTy::U128)), plain(option(int())), plain(array(option(Ty::Bool), 2)), plain(option(Ty::Int(IntTy::I128))), 
        Box::new(|b| { b.add_fn(case("other", Ty::Unit, |f| { f.param("x", array(boxed(int()), 1), ParamMode::Ref); vec![ret_unit()] })); }),
        made(int(), use_(cint(3, I))), made(Ty::Int(IntTy::U64), cast(cint(3, I), IntTy::U64)), made(Ty::Int(IntTy::I128), cast(cint(3, I), IntTy::I128)),
        made(option(int()), Rvalue::Some(cint(1, I))), made(array(int(), 2), Rvalue::Repeat { elem: cint(1, I), len: 2 }),
        Box::new(|b| { b.add_struct(M, "Pair", &[("a", int()), ("b", Ty::Bool)], true); }),
        Box::new(|b| { b.add_struct(M, "Own", &[("v", boxed(int()))], false); }),
        Box::new(|b| { b.add_struct(M, "Place", &[("0", int())], true); }),
        Box::new(|b| { b.add_enum(M, "Color", &["Red", "Green"]); }),
        Box::new(move |b| { shape(b); }),
        says(int(), |f, x| s_lt(s_lift(f.var(x)), s_lift(s_max(IntTy::I64)))),
        says(int(), |f, x| s_lt(s_lift(f.var(x)), s_lift(s_max(IntTy::I128)))),
        says(int(), |f, x| s_lt(s_lift(f.var(x)), s_lift(s_min(IntTy::U128)))),
        says(option(int()), |f, x| s_eq(Spec::new(SpecKind::Tag(Box::new(f.var(x))), Ty::MathInt, makoto_base::Span::DUMMY), s_int(1))),
        says(option(int()), |f, x| { let b = f.binder("k", int()); let e = f.var(x); s_match(e, vec![(SpecPattern::Some(Some(b.clone())), s_lt(s_lift(s_bound(&b)), s_int(5))), (SpecPattern::None, s_bool(true))]) }),
        says(int(), |f, x| { let b = f.binder("k", int()); let e = s_eq(s_bound(&b), f.var(x)); s_exists(vec![b], e) }),
        says(int(), |f, _| { let b = f.binder("k", Ty::Int(IntTy::U128)); let e = s_le(s_int(0), s_lift(s_bound(&b))); s_forall(vec![b], e) }),
        says(int(), |f, x| { let b = f.binder("k", Ty::MathInt); let v = s_lift(f.var(x)); let e = s_le(s_bound(&b), s_int(9)); s_let(b, v, e) }),
        says(Ty::Int(IntTy::U32), |f, x| s_eq(s_machine(MachineOp::BitNot, IntTy::U32, vec![f.var(x)]), s_mint(4, IntTy::U32))),
        says(int(), |_, _| s_eq(s_machine(MachineOp::CastWrap, IntTy::I128, vec![s_int(4)]), s_machine(MachineOp::CastWrap, IntTy::I128, vec![s_int(5)]))),
        says(int(), |f, x| s_eq(s_some(f.var(x)), s_none(int()))),
        says(array(int(), 3), |f, x| s_eq(s_len(s_subrange(s_view(f.var(x)), s_int(0), s_int(2))), s_int(2))),
        round(break_(0)), round(continue_(0)), round(ret_unit()), round(unreachable()), round(assert_(s_bool(true))),
        Box::new(|b| { b.add_fn(case("other", Ty::Unit, |f| {
            f.without_termination();
            vec![ret_unit()]
        })); }),
        Box::new(|b| { b.add_fn(case("other", int(), |f| {
            let (o, x) = (f.param("o", option(int()), V), f.temp(int()));
            vec![variant_check(pl(o), 1), let_(x, load(pl_payload(pl(o), 1, 0))), ret(copy(x))]
        })); }),
        Box::new(|b| { b.add_fn(case("other", Ty::Unit, |f| {
            let (o, c) = (f.param("o", option(int()), V), f.param("c", Ty::Bool, V));
            vec![switch(copy(c), vec![(Pattern::Bool(true), vec![]), (Pattern::Wildcard, vec![])]), switch(copy(o), vec![(Pattern::None, vec![]), (Pattern::Wildcard, vec![])]), ret_unit()]
        })); }),
        Box::new(|b| { b.add_fn(case("other", Ty::Int(IntTy::Usize), |f| {
            let (v, t) = (f.param("v", array(int(), 3), ParamMode::Ref), f.temp(index()));
            vec![let_(t, Rvalue::Len(pl(v))), ret(copy(t))]
        })); }),
        Box::new(|b| { b.add_fn(case("other", Ty::Unit, |f| { let v = f.param("v", boxed(int()), V); vec![drop_(pl(v)), ret_unit()] })); }),
        Box::new(|b| {
            let mut f = SpecFnBuilder::new(M, "half", Ty::MathInt);
            f.public();
            let n = f.param("n", Ty::MathInt);
            b.add_spec_fn(f.finish(None, s_div(s_local(n, Ty::MathInt), s_int(2))));
        }),
        Box::new(|b| {
            let mut f = SpecFnBuilder::new(M, "wide", Ty::MathInt);
            f.public();
            let n = f.param("n", Ty::Int(IntTy::U128));
            b.add_spec_fn(f.finish(None, s_lift(s_local(n, Ty::Int(IntTy::U128)))));
        }),
        Box::new(|b| {
            let mut f = SpecFnBuilder::new(M, "wide", Ty::MathInt);
            f.public();
            let n = f.param("n", Ty::MathInt);
            b.add_spec_fn(f.finish(None, s_add(s_local(n, Ty::MathInt), s_lift(s_max(IntTy::U128)))));
        }),
    ];
    adds.iter().map(|add| {
        let mut b = ProgramBuilder::new("goals");
        for (name, t) in [("words", int()), ("bytes", byte())] {
            b.add_fn(told(name, Ty::Unit, |f| { f.param("s", slice(t), ParamMode::Ref); vec![ret_unit()] }));
        }
        add(&mut b);
        closed(b)
    }).collect()
}

fn closed(mut b: ProgramBuilder) -> Program {
    let mut main = FnBuilder::new(M, "main", Ty::Unit);
    main.public();
    let id = b.add_fn(main.finish(vec![ret_unit()]));
    b.set_entry(id);
    b.finish()
}

/// Calls that the random programs reach rarely.
fn calls() -> Program {
    use BinOp as B;
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let small = |f: &FnBuilder, l| s_and(s_le(s_int(0), s_lift(f.var(l))), s_le(s_lift(f.var(l)), s_int(100)));
    let one = |x| vec![Arg::Value(x)];
    // Contracts with a requirement of two parts, and one that names the old value.
    let bump = b.add_fn(case("bump", int(), |f| {
        let n = f.param("n", int(), V);
        let p = small(f, n);
        f.requires(p);
        f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(s_old(f.var(n))), s_int(1))));
        let t = f.temp(int());
        vec![let_(t, bin(B::Add, copy(n), cint(1, I))), ret(copy(t))]
    }));
    let check = b.add_fn(case("check", Ty::Unit, |f| {
        let (n, c) = (f.param("n", int(), V), f.param("c", Ty::Bool, V));
        f.requires(s_implies(f.var(c), s_le(at(f, n), s_int(7))));
        f.ensures(s_iff(f.var(c), s_or(f.var(c), s_lt(at(f, n), s_int(-9)))));
        vec![ret_unit()]
    }));
    let swap = b.add_fn(case("swap", Ty::Struct(PAIR), |f| {
        let (q, a) = (f.param("q", Ty::Struct(PAIR), V), f.param("a", array(int(), 4), V));
        f.requires(s_lt(s_lift(s_field(f.var(q), 0, int())), s_lift(s_index(s_view(f.var(a)), s_int(2)))));
        f.ensures(s_eq(f.result(), f.var(q)));
        vec![ret(copy(q))]
    }));
    b.add_fn(case("twice", int(), |f| {
        let n = f.param("n", int(), V);
        let p = small(f, n);
        f.requires(p);
        f.ensures(s_eq(s_lift(f.result()), s_add(at(f, n), s_int(2))));
        let (x, y) = (f.temp(int()), f.temp(int()));
        vec![call(Some(x), bump, one(copy(n))), call(Some(y), bump, one(copy(x))), ret(copy(y))]
    }));
    b.add_fn(case("quiet", Ty::Unit, |f| {
        let n = f.param("n", int(), V);
        let args = |c| vec![Arg::Value(copy(n)), Arg::Value(cbool(c))];
        vec![call(None, check, args(false)), call(None, check, args(true)), ret_unit()]
    }));
    b.add_fn(case("records", Ty::Struct(PAIR), |f| {
        let (q, a, k) = (f.param("q", Ty::Struct(PAIR), V), f.param("a", array(int(), 4), V), f.local_mut("k", int()));
        let (r, t, x) = (f.temp(Ty::Struct(PAIR)), f.temp(Ty::Struct(PAIR)), f.temp(int()));
        let args = |q| vec![Arg::Value(copy(q)), Arg::Value(copy(a))];
        vec![call(Some(r), swap, args(q)), let_(x, load(pl_field(r, &[0]))), assign(pl(k), copy(x)), call(Some(t), swap, args(r)), ret(copy(t))]
    }));
    // The result of a call in a loop, which its invariant names through a variable.
    b.add_fn(case("rounds", int(), |f| {
        let (n, i) = (f.param("n", int(), V), f.local_mut("i", int()));
        let p = small(f, n);
        f.requires(p);
        f.ensures(s_eq(s_lift(f.result()), at(f, n)));
        let (go, first) = test(f, B::Lt, copy(i), copy(n));
        let x = f.temp(int());
        let row = vec![s_le(s_int(0), at(f, i)), s_le(at(f, i), at(f, n))];
        let body = vec![call(Some(x), bump, one(copy(i))), assign(pl(i), copy(x))];
        vec![assign(pl(i), cint(0, I)), while_(vec![first], copy(go), row, vec![s_sub(at(f, n), at(f, i))], body), ret(copy(i))]
    }));
    // Recursion with a measure, below branches and with none of the results used.
    let down = b.reserve_fn();
    b.define_fn(down, case("down", int(), |f| {
        let n = f.param("n", int(), V);
        let p = small(f, n);
        f.requires(p);
        f.ensures(s_eq(s_lift(f.result()), s_int(0)));
        f.decreases(at(f, n));
        let (c, t) = test(f, B::Eq, copy(n), cint(0, I));
        let (m, x) = (f.temp(int()), f.temp(int()));
        vec![t, if_(copy(c), vec![ret(cint(0, I))], vec![]), let_(m, bin(B::Sub, copy(n), cint(1, I))), call(Some(x), down, one(copy(m))), ret(copy(x))]
    }));
    let pair = b.reserve_fn();
    b.define_fn(pair, case("lexical", Ty::Unit, |f| {
        let (n, m) = (f.param("n", int(), V), f.param("m", int(), V));
        f.requires(s_le(s_int(0), at(f, n)));
        f.requires(s_le(s_int(0), at(f, m)));
        f.decreases(at(f, n));
        f.decreases(at(f, m));
        let (c, t) = test(f, B::Eq, copy(m), cint(0, I));
        let (d, u) = test(f, B::Eq, copy(n), cint(0, I));
        let (x, y) = (f.temp(int()), f.temp(int()));
        vec![
            t, u,
            if_(copy(c), vec![if_(copy(d), vec![ret_unit()], vec![]), let_(x, bin(B::Sub, copy(n), cint(1, I))), call(None, pair, vec![Arg::Value(copy(x)), Arg::Value(cint(5, I))])],
                vec![let_(y, bin(B::Sub, copy(m), cint(1, I))), call(None, pair, vec![Arg::Value(copy(n)), Arg::Value(copy(y))])]),
            ret_unit(),
        ]
    }));
    // Without termination no measure is asked for.
    let spin = b.reserve_fn();
    b.define_fn(spin, case("spin", int(), |f| {
        f.without_termination();
        let n = f.param("n", int(), V);
        f.ensures(s_eq(s_lift(f.result()), s_int(3)));
        let x = f.temp(int());
        vec![call(Some(x), spin, one(copy(n))), ret(copy(x))]
    }));
    b.add_fn(case("never", int(), |f| {
        f.without_termination();
        let x = f.temp(int());
        let (c, t) = test(f, B::Lt, copy(x), cint(0, I));
        vec![call(Some(x), spin, one(cint(1, I))), t, if_(copy(c), vec![unreachable()], vec![]), ret(copy(x))]
    }));
    closed(b)
}

/// Random functions on values that own boxes. `live` are the locals that hold a
/// complete value. Branches end with the same of them, and a loop moves none.
struct Owners<'d> {
    f: FnBuilder,
    dice: &'d mut Dice,
    live: Vec<LocalId>,
    /// Mutable locals of each type.
    spare: Vec<LocalId>,
    x: LocalId,
    ints: Vec<LocalId>,
}

impl Owners<'_> {
    /// An integer inside a value of type `t`.
    fn cell(t: &Ty, l: LocalId, second: bool) -> Place {
        match t {
            Ty::Struct(_) if second => pl_field(l, &[1]),
            Ty::Struct(_) => pl_deref(pl_field(l, &[0])),
            Ty::Box(t) if **t == Ty::Struct(PAIR) => {
                let mut q = pl_deref(pl(l));
                q.proj.push(Proj::Field(0));
                q
            }
            _ => pl_deref(pl(l)),
        }
    }
    fn find(&mut self, good: impl Fn(&Ty) -> bool) -> Option<LocalId> {
        let all: Vec<_> = self.live.iter().copied().filter(|l| good(self.f.ty(*l))).collect();
        if all.is_empty() { None } else { Some(self.dice.pick(&all)) }
    }
    fn number(&mut self) -> Operand {
        if self.dice.chance(25) { cint(self.dice.below(9) as i128 - 4, I) } else { copy(self.dice.pick(&self.ints)) }
    }
    fn read(&mut self, out: &mut Block) {
        let Some(l) = self.find(|t| !matches!(t, Ty::Option(_))) else { return };
        let q = Self::cell(self.f.ty(l), l, self.dice.chance(40));
        let t = self.f.temp(int());
        let u = self.f.temp(int());
        let v = self.number();
        let op = self.dice.pick(&[BinOp::Add, BinOp::Sub, BinOp::AddWrap, BinOp::Div]);
        out.extend([let_(t, load(q)), let_(u, bin(op, copy(t), v)), assign(pl(self.x), copy(u))]);
    }
    fn write(&mut self, out: &mut Block) {
        let spare = self.spare.clone();
        let all: Vec<_> = self.live.iter().copied().filter(|l| spare.contains(l) && !matches!(self.f.ty(*l), Ty::Option(_))).collect();
        if !all.is_empty() {
            let l = self.dice.pick(&all);
            let q = Self::cell(self.f.ty(l), l, self.dice.chance(40));
            out.push(assign(q, self.number()));
        }
    }
    fn gone(&mut self, l: LocalId) {
        self.live.retain(|x| *x != l);
    }
    /// A move of a whole value to an empty local.
    fn shift(&mut self, out: &mut Block) {
        let live = self.live.clone();
        let Some(l) = self.find(|_| true) else { return };
        let t = self.f.ty(l).clone();
        if let Some(m) = self.spare.iter().copied().find(|m| !live.contains(m) && *self.f.ty(*m) == t) {
            out.push(assign(pl(m), mov(l)));
            self.gone(l);
            self.live.push(m);
        }
    }
    fn part(&mut self, depth: usize, out: &mut Block) {
        match self.dice.below(if depth > 0 { 11 } else { 8 }) {
            0 | 1 => self.read(out),
            2 => self.write(out),
            3 => self.shift(out),
            4 => {
                if let Some(l) = self.find(|t| *t == boxed(int())) {
                    let t = self.f.temp(int());
                    out.extend([let_(t, unbox(l)), assign(pl(self.x), copy(t))]);
                    self.gone(l);
                }
            }
            5 => {
                if let Some(l) = self.find(|t| *t == boxed(int())) {
                    let t = self.f.temp(Ty::Struct(OWN));
                    let v = self.number();
                    out.push(let_(t, Rvalue::Struct { ty: OWN, fields: vec![mov(l), v] }));
                    self.gone(l);
                    self.live.push(t);
                }
            }
            6 => {
                // One part leaves and another takes its place.
                let (b, spare) = (self.find(|t| *t == boxed(int())), self.spare.clone());
                let all: Vec<_> = self.live.iter().copied().filter(|l| spare.contains(l) && *self.f.ty(*l) == Ty::Struct(OWN)).collect();
                if let (Some(b), false) = (b, all.is_empty()) {
                    let q = pl_field(self.dice.pick(&all), &[0]);
                    out.extend([drop_(q.clone()), assign(q, mov(b))]);
                    self.gone(b);
                }
            }
            7 => {
                if let Some(l) = self.find(|_| true) {
                    out.push(drop_(pl(l)));
                    self.gone(l);
                }
            }
            8 | 9 => {
                let open = self.find(|t| matches!(t, Ty::Option(_)));
                let before = self.live.clone();
                let mut ends = vec![];
                for k in 0..2 {
                    self.live = before.clone();
                    let mut code = vec![];
                    let mut bound = None;
                    if let Some(o) = open {
                        self.gone(o);
                        if k == 0 {
                            let b = self.f.local("w", boxed(int()));
                            self.live.push(b);
                            bound = Some(b);
                        }
                    }
                    for _ in 0..1 + self.dice.below(3) {
                        self.part(depth - 1, &mut code);
                    }
                    ends.push((code, self.live.clone(), bound));
                }
                let both: Vec<_> = ends[0].1.iter().copied().filter(|l| ends[1].1.contains(l)).collect();
                for (code, live, _) in &mut ends {
                    code.extend(live.iter().filter(|l| !both.contains(l)).map(|l| drop_(pl(*l))));
                }
                self.live = both;
                let (no, yes) = (ends.pop().unwrap(), ends.pop().unwrap());
                if let Some(o) = open {
                    let bind = Pattern::Bind { variant: 1, binds: vec![yes.2] };
                    out.push(switch(mov(o), vec![(bind, yes.0), (Pattern::None, no.0)]));
                } else {
                    let c = self.f.temp(Ty::Bool);
                    let v = self.number();
                    out.extend([let_(c, bin(BinOp::Lt, copy(self.x), v)), if_(copy(c), yes.0, no.0)]);
                }
            }
            _ => {
                let mut body = vec![];
                for _ in 0..1 + self.dice.below(3) {
                    if self.dice.chance(50) { self.read(&mut body) } else { self.write(&mut body) }
                }
                let c = self.f.temp(Ty::Bool);
                let (x, n) = (self.f.var(self.x), self.number());
                let test = let_(c, bin(BinOp::Lt, copy(self.x), n));
                let low = s_le(s_int(-9), s_lift(x.clone()));
                out.push(while_(vec![test], copy(c), vec![low], vec![s_sub(s_int(9), s_lift(x))], body));
            }
        }
    }
}

fn owners(name: &str, dice: &mut Dice) -> Func {
    let kinds = [boxed(int()), boxed(Ty::Struct(PAIR)), Ty::Struct(OWN), option(boxed(int()))];
    let answer = if dice.chance(50) { int() } else { dice.pick(&kinds) };
    let mut f = FnBuilder::new(M, name, answer.clone());
    f.public();
    let n = f.param("n", int(), V);
    let mut live = vec![];
    for name in ["a", "b", "c", "d"] {
        let t = if name == "a" && answer != int() { answer.clone() } else { dice.pick(&kinds) };
        live.push(f.param(name, t, V));
    }
    let spare: Vec<_> = kinds.iter().zip(["p", "q", "r", "s"]).map(|(t, n)| f.local_mut(n, t.clone())).collect();
    let x = f.local_mut("x", int());
    f.requires(s_lt(s_lift(f.var(n)), s_int(100)));
    for l in live.clone() {
        if *f.ty(l) == Ty::Struct(OWN) {
            f.requires(s_le(s_int(0), s_lift(s_field(f.var(l), 1, int()))));
        }
    }
    if answer == int() {
        f.ensures(s_le(s_lift(f.result()), s_int(100)));
    } else if answer == Ty::Struct(OWN) {
        f.ensures(s_le(s_int(0), s_lift(s_field(f.result(), 1, int()))));
    }
    let mut g = Owners { f, dice, live, spare, x, ints: vec![n, x] };
    let mut code = vec![assign(pl(x), copy(n))];
    for _ in 0..3 + g.dice.below(6) {
        g.part(2, &mut code);
    }
    let r = if answer == int() { None } else { g.find(|t| *t == answer) };
    if let (None, true) = (r, answer != int()) {
        // Every value of the type is gone.
        code.push(unreachable());
        return g.f.finish(code);
    }
    code.extend(g.live.iter().filter(|l| Some(**l) != r).map(|l| drop_(pl(*l))));
    code.push(ret(r.map_or(copy(x), mov)));
    g.f.finish(code)
}

/// A function of one integer type, whose locals are named as they are declared.
fn case(name: &str, ret: Ty, body: impl FnOnce(&mut FnBuilder) -> Block) -> Func {
    let mut f = FnBuilder::new(M, name, ret);
    f.public();
    let code = body(&mut f);
    f.finish(code)
}

const I: IntTy = IntTy::I32;
const V: ParamMode = ParamMode::Value;

fn int() -> Ty {
    Ty::Int(I)
}

/// `dst = a op b` through a temporary, as the front end writes it.
fn step(f: &mut FnBuilder, dst: LocalId, op: BinOp, a: Operand, b: Operand) -> Block {
    let t = f.ty(dst).clone();
    let t = f.temp(t);
    vec![let_(t, bin(op, a, b)), assign(pl(dst), copy(t))]
}

fn test(f: &mut FnBuilder, op: BinOp, a: Operand, b: Operand) -> (LocalId, Stmt) {
    let t = f.temp(Ty::Bool);
    (t, let_(t, bin(op, a, b)))
}

/// The two programs of `DataGoalInstance.lean`.
fn product() -> Func {
    case("product", int(), |f| {
        let (n, m) = (f.param("n", int(), V), f.param("m", int(), V));
        let (i, s, j) = (f.local_mut("i", int()), f.local_mut("s", int()), f.local_mut("j", int()));
        let at = |f: &FnBuilder, l| s_lift(f.var(l));
        for l in [n, m] {
            f.requires(s_le(s_int(0), at(f, l)));
            f.requires(s_le(at(f, l), s_int(100)));
        }
        f.ensures(s_eq(s_lift(f.result()), s_mul(at(f, n), at(f, m))));
        let (go, first) = test(f, BinOp::Lt, copy(i), copy(n));
        let (on, second) = test(f, BinOp::Lt, copy(j), copy(m));
        let mut inner = step(f, s, BinOp::Add, copy(s), cint(1, I));
        inner.extend(step(f, j, BinOp::Add, copy(j), cint(1, I)));
        let row = vec![
            s_le(s_int(0), at(f, j)),
            s_le(at(f, j), at(f, m)),
            s_eq(at(f, s), s_add(s_mul(at(f, i), at(f, m)), at(f, j))),
        ];
        let mut outer = vec![assign(pl(j), cint(0, I))];
        outer.push(while_(vec![second], copy(on), row, vec![s_sub(at(f, m), at(f, j))], inner));
        outer.extend(step(f, i, BinOp::Add, copy(i), cint(1, I)));
        let table = vec![s_le(s_int(0), at(f, i)), s_le(at(f, i), at(f, n)), s_eq(at(f, s), s_mul(at(f, i), at(f, m)))];
        vec![
            assign(pl(i), cint(0, I)),
            assign(pl(s), cint(0, I)),
            while_(vec![first], copy(go), table, vec![s_sub(at(f, n), at(f, i))], outer),
            ret(copy(s)),
        ]
    })
}

fn next() -> Func {
    case("next", int(), |f| {
        let n = f.param("n", int(), V);
        f.ensures(s_eq(s_lift(f.result()), s_add(s_lift(f.var(n)), s_int(1))));
        let t = f.temp(int());
        vec![let_(t, bin(BinOp::Add, copy(n), cint(1, I))), ret(copy(t))]
    })
}

/// Shapes of control flow and state that the random programs reach rarely.
fn directed() -> Vec<Func> {
    use BinOp as B;
    let up = |f: &mut FnBuilder, l| step(f, l, B::Add, copy(l), cint(1, I));
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let mut out = vec![];
    out.push(case("old_parameter", int(), |f| {
        let (a, c, x) = (f.param("a", int(), V), f.param("c", Ty::Bool, V), f.local_mut("x", int()));
        f.ensures(s_eq(s_lift(f.result()), s_lift(s_old(f.var(a)))));
        vec![if_(copy(c), vec![assign(pl(x), cint(0, I))], vec![assign(pl(x), copy(a))]), ret(copy(x))]
    }));
    out.push(case("early", int(), |f| {
        let a = f.param("a", int(), V);
        let (c, t) = test(f, B::Eq, copy(a), cint(i128::from(i32::MIN), I));
        let r = f.temp(int());
        f.ensures(s_ge(s_lift(f.result()), at(f, a)));
        vec![t, if_(copy(c), vec![ret(copy(a))], vec![]), let_(r, un(UnOp::Neg, copy(a))), ret(copy(r))]
    }));
    out.push(case("early_else", int(), |f| {
        let (a, c) = (f.param("a", int(), V), f.param("c", Ty::Bool, V));
        let r = f.temp(int());
        vec![if_(copy(c), vec![], vec![ret(cint(3, I))]), let_(r, un(UnOp::BitNot, copy(a))), ret(copy(r))]
    }));
    out.push(case("both_return", Ty::Bool, |f| {
        let c = f.param("c", Ty::Bool, V);
        f.ensures(s_iff(f.result(), s_not(f.var(c))));
        vec![if_(copy(c), vec![ret(cbool(false))], vec![ret(cbool(true))])]
    }));
    out.push(case("join_same", int(), |f| {
        let (a, c, x) = (f.param("a", int(), V), f.param("c", Ty::Bool, V), f.local_mut("x", int()));
        vec![assign(pl(x), copy(a)), if_(copy(c), vec![], vec![]), ret(copy(x))]
    }));
    out.push(case("join_one", int(), |f| {
        let (a, c, x) = (f.param("a", int(), V), f.param("c", Ty::Bool, V), f.local_mut("x", int()));
        vec![assign(pl(x), copy(a)), if_(copy(c), vec![assign(pl(x), cint(0, I))], vec![]), ret(copy(x))]
    }));
    out.push(case("join_lost", int(), |f| {
        let (a, c, x) = (f.param("a", int(), V), f.param("c", Ty::Bool, V), f.local_mut("x", int()));
        vec![if_(copy(c), vec![assign(pl(x), copy(a))], vec![]), assign(pl(x), cint(1, I)), ret(copy(x))]
    }));
    out.push(case("join_three", int(), |f| {
        let (c, d) = (f.param("c", Ty::Bool, V), f.param("d", Ty::Bool, V));
        let x = f.local_mut("x", int());
        let set = |v| vec![assign(pl(x), cint(v, I))];
        f.ensures(s_implies(f.var(c), s_eq(s_lift(f.result()), s_int(1))));
        vec![if_(copy(c), set(1), vec![if_(copy(d), set(2), set(3))]), ret(copy(x))]
    }));
    out.push(case("dead_arm", int(), |f| {
        let a = f.param("a", int(), V);
        f.requires(s_lt(at(f, a), s_int(9)));
        let (c, t) = test(f, B::Lt, copy(a), cint(9, I));
        vec![t, if_(copy(c), vec![], vec![unreachable()]), ret(copy(a))]
    }));
    out.push(case("shadows", int(), |f| {
        let a = f.param("x", int(), V);
        let (x, y) = (f.local_mut("x", int()), f.local_mut("x", int()));
        let mut code = vec![assign(pl(x), copy(a)), assign(pl(y), copy(x))];
        code.extend(up(f, y));
        code.extend(up(f, x));
        code.push(ret(copy(y)));
        code
    }));
    out.push(case("unit_result", Ty::Unit, |f| {
        let a = f.param("a", int(), V);
        f.requires(s_lt(at(f, a), s_int(7)));
        f.ensures(s_lt(at(f, a), s_int(8)));
        f.ensures(s_eq(s_old(at(f, a)), at(f, a)));
        vec![ret_unit()]
    }));
    // Loops: exits from an inner loop, `old`, no entry value, no measure.
    out.push(case("leave_outer", int(), |f| {
        let n = f.param("n", int(), V);
        let (i, j) = (f.local_mut("i", int()), f.local_mut("j", int()));
        let (c, t) = test(f, B::Lt, copy(i), copy(n));
        let (d, u) = test(f, B::Lt, copy(j), copy(i));
        let (e, v) = test(f, B::Eq, copy(j), cint(5, I));
        let (g, w) = test(f, B::Eq, copy(j), cint(6, I));
        let mut inner = vec![v, if_(copy(e), vec![break_(1)], vec![]), w];
        let mut again = up(f, i);
        again.push(continue_(1));
        inner.push(if_(copy(g), again, vec![]));
        inner.extend(up(f, j));
        let mut outer = vec![
            assign(pl(j), cint(0, I)),
            while_(vec![u], copy(d), vec![s_le(s_int(0), at(f, j))], vec![s_sub(at(f, i), at(f, j))], inner),
        ];
        outer.extend(up(f, i));
        vec![
            assign(pl(i), cint(0, I)),
            while_(vec![t], copy(c), vec![s_le(s_int(0), at(f, i))], vec![s_sub(at(f, n), at(f, i))], outer),
            ret(copy(i)),
        ]
    }));
    out.push(case("three_exits", int(), |f| {
        let (n, c) = (f.param("n", int(), V), f.param("c", Ty::Bool, V));
        let (i, x) = (f.local_mut("i", int()), f.local_mut("x", int()));
        let (g, t) = test(f, B::Lt, copy(i), copy(n));
        let (h, u) = test(f, B::Eq, copy(i), cint(3, I));
        let mut body = vec![
            u,
            if_(copy(h), vec![assign(pl(x), cint(10, I)), break_(0)], vec![]),
            if_(copy(c), vec![assign(pl(x), cint(20, I)), break_(0)], vec![]),
        ];
        body.extend(up(f, i));
        f.ensures(s_ge(s_lift(f.result()), s_int(0)));
        let inv = vec![s_and(s_le(s_int(0), at(f, i)), s_eq(at(f, x), s_int(0))), s_le(s_old(at(f, n)), at(f, n))];
        vec![
            assign(pl(i), cint(0, I)),
            assign(pl(x), cint(0, I)),
            while_(vec![t], copy(g), inv, vec![s_sub(at(f, n), at(f, i))], body),
            ret(copy(x)),
        ]
    }));
    out.push(case("late_entry", int(), |f| {
        let (n, x) = (f.param("n", int(), V), f.local_mut("x", int()));
        let (g, t) = test(f, B::Lt, copy(n), cint(0, I));
        let head = vec![assign(pl(x), cint(4, I)), t];
        let body = vec![assign(pl(x), cint(5, I)), continue_(0)];
        vec![while_(head, copy(g), vec![s_le(at(f, n), at(f, n))], vec![at(f, n)], body), ret(copy(x))]
    }));
    out.push(case("head_returns", int(), |f| {
        let (n, c) = (f.param("n", int(), V), f.param("c", Ty::Bool, V));
        let i = f.local_mut("i", int());
        let mut head = vec![if_(copy(c), vec![ret(copy(i))], vec![])];
        head.extend(up(f, i));
        let (g, t) = test(f, B::Lt, copy(i), copy(n));
        head.push(t);
        let inv = vec![s_le(s_int(0), at(f, i))];
        let code = while_(head, copy(g), inv, vec![s_sub(at(f, n), at(f, i))], vec![]);
        vec![assign(pl(i), cint(0, I)), code, ret(copy(i))]
    }));
    out.push(case("head_leaves", int(), |f| {
        let (n, i) = (f.param("n", int(), V), f.local_mut("i", int()));
        let (g, t) = test(f, B::Lt, copy(i), copy(n));
        let mut round = up(f, i);
        round.push(while_exiting_head(vec![break_(1)], vec![], vec![s_int(1)]));
        let measure = vec![s_sub(at(f, n), at(f, i))];
        vec![assign(pl(i), cint(0, I)), while_(vec![t], copy(g), vec![], measure, round), ret(copy(i))]
    }));
    out.push(case("forever", int(), |f| {
        f.without_termination();
        let i = f.local_mut("i", int());
        let body = step(f, i, B::AddWrap, copy(i), cint(1, I));
        vec![assign(pl(i), cint(0, I)), while_(vec![], cbool(true), vec![], vec![], body), ret(copy(i))]
    }));
    out.push(case("never", int(), |f| {
        let i = f.local_mut("i", int());
        let body = up(f, i);
        vec![assign(pl(i), cint(0, I)), while_(vec![], cbool(false), vec![], vec![s_int(0)], body), ret(copy(i))]
    }));
    out.push(case("two_measures", int(), |f| {
        let (n, m) = (f.param("n", int(), V), f.param("m", int(), V));
        let (i, j) = (f.local_mut("i", int()), f.local_mut("j", int()));
        let (g, t) = test(f, B::Gt, copy(i), cint(0, I));
        let (h, u) = test(f, B::Gt, copy(j), cint(0, I));
        let less = step(f, j, B::Sub, copy(j), cint(1, I));
        let mut next = step(f, i, B::Sub, copy(i), cint(1, I));
        next.push(assign(pl(j), copy(m)));
        let measure = vec![at(f, i), at(f, j), s_int(7)];
        let inv = vec![s_and(s_le(s_int(0), at(f, i)), s_le(at(f, j), at(f, m)))];
        f.requires(s_and(s_le(s_int(0), at(f, n)), s_le(s_int(0), at(f, m))));
        let loop_ = while_(vec![t], copy(g), inv, measure, vec![u, if_(copy(h), less, next)]);
        vec![assign(pl(i), copy(n)), assign(pl(j), copy(m)), loop_, ret(copy(i))]
    }));
    out.push(case("loop_twice", int(), |f| {
        let (n, i) = (f.param("n", int(), V), f.local_mut("i", int()));
        let mut code = vec![assign(pl(i), cint(0, I))];
        for k in 1..=2 {
            let (g, t) = test(f, B::Lt, copy(i), copy(n));
            let body = step(f, i, B::Add, copy(i), cint(k, I));
            code.push(while_(vec![t], copy(g), vec![s_le(s_int(0), at(f, i))], vec![s_sub(at(f, n), at(f, i))], body));
        }
        code.push(ret(copy(i)));
        code
    }));
    out.push(case("quantity", int(), |f| {
        let a = f.param("a", int(), V);
        let b = f.binder("d", Ty::MathInt);
        f.requires(s_let(b.clone(), s_int(3), s_and(s_ne(at(f, a), s_bound(&b)), s_ge(s_div(at(f, a), s_bound(&b)), s_int(0)))));
        f.ensures(s_eq(s_if(s_lt(at(f, a), s_int(0)), s_neg(at(f, a)), at(f, a)), s_lift(f.result())));
        vec![ret(copy(a))]
    }));
    out
}

/// Each machine operator and cast at each of the integer types.
fn table() -> Vec<Func> {
    use BinOp as B;
    let mut out = vec![];
    for t in TYPES {
        for op in [
            B::Add, B::Sub, B::Mul, B::AddWrap, B::SubWrap, B::MulWrap, B::Div, B::Rem, B::Shl, B::ShlWrap, B::Shr, B::BitAnd,
            B::BitOr, B::BitXor, B::Eq, B::Ne, B::Lt, B::Le, B::Gt, B::Ge,
        ] {
            let shift = matches!(op, B::Shl | B::ShlWrap | B::Shr);
            let logic = matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge);
            let ret_ty = if logic { Ty::Bool } else { Ty::Int(t) };
            out.push(case(&format!("{op:?}_{t:?}").to_lowercase(), ret_ty.clone(), |f| {
                let (a, b) = (f.param("a", Ty::Int(t), V), f.param("b", Ty::Int(if shift { IntTy::U32 } else { t }), V));
                let r = f.temp(ret_ty);
                vec![let_(r, bin(op, copy(a), copy(b))), ret(copy(r))]
            }));
        }
        for op in [UnOp::BitNot, UnOp::Neg] {
            if op == UnOp::BitNot || t.signed() {
                out.push(case(&format!("{op:?}_{t:?}").to_lowercase(), Ty::Int(t), |f| {
                    let (a, r) = (f.param("a", Ty::Int(t), V), f.temp(Ty::Int(t)));
                    vec![let_(r, un(op, copy(a))), ret(copy(r))]
                }));
            }
        }
        for to in TYPES {
            out.push(case(&format!("cast_{t:?}_{to:?}").to_lowercase(), Ty::Int(to), |f| {
                let a = f.param("a", Ty::Int(t), V);
                let (r, w) = (f.temp(Ty::Int(to)), f.temp(Ty::Int(to)));
                f.ensures(s_eq(s_machine(MachineOp::Cast, to, vec![s_lift(f.var(a))]), f.result()));
                vec![let_(r, cast(copy(a), to)), let_(w, cast_wrap(copy(a), to)), ret(copy(w))]
            }));
        }
    }
    out
}

/// The types that every program defines.
const PAIR: TypeId = TypeId(0);
const NEST: TypeId = TypeId(1);
const COLOR: TypeId = TypeId(2);
const SHAPE: TypeId = TypeId(3);
const OWN: TypeId = TypeId(4);
const CELL: TypeId = TypeId(5);

fn array(t: Ty, n: u32) -> Ty {
    Ty::Array(Box::new(t), n)
}
fn slice(t: Ty) -> Ty {
    Ty::Slice(Box::new(t))
}
fn option(t: Ty) -> Ty {
    Ty::Option(Box::new(t))
}
fn boxed(t: Ty) -> Ty {
    Ty::Box(Box::new(t))
}
fn byte() -> Ty {
    Ty::Int(IntTy::U8)
}
fn index() -> Ty {
    Ty::Int(IntTy::Usize)
}

fn types(b: &mut ProgramBuilder) {
    assert_eq!(b.add_struct(M, "Pair", &[("a", int()), ("b", Ty::Bool)], true), PAIR);
    let parts = [("p", Ty::Struct(PAIR)), ("xs", array(byte(), 3)), ("o", option(int()))];
    assert_eq!(b.add_struct(M, "Nest", &parts, true), NEST);
    assert_eq!(b.add_enum(M, "Color", &["Red", "Green", "Blue"]), COLOR);
    let cases = [("Dot", vec![]), ("Line", vec![int()]), ("Rect", vec![int(), byte()]), ("Tagged", vec![Ty::Struct(PAIR), option(byte())])];
    assert_eq!(b.add_payload_enum(M, "Shape", &cases), SHAPE);
    assert_eq!(b.add_struct(M, "Own", &[("v", boxed(int())), ("n", int())], false), OWN);
    assert_eq!(b.add_struct_02(M, "Cell", &[("v", boxed(int()))], false, true, None), CELL);
}

fn load(q: Place) -> Rvalue {
    Rvalue::Load(q)
}

/// A case with one more clause. Its definedness goal lists the facts of the
/// parameters and the result, also where the body has no claims.
fn told(name: &str, ret: Ty, body: impl FnOnce(&mut FnBuilder) -> Block) -> Func {
    case(name, ret, |f| {
        let code = body(f);
        f.ensures(s_eq(s_div(s_int(6), s_int(2)), s_int(3)));
        code
    })
}

/// Aggregates: right-hand sides, paths, checks, `Switch`, contracts.
fn aggregates() -> Vec<Func> {
    use BinOp as B;
    let at = |f: &FnBuilder, l| s_lift(f.var(l));
    let (pair, nest, color, shape) = (Ty::Struct(PAIR), Ty::Struct(NEST), Ty::Enum(COLOR), Ty::Enum(SHAPE));
    let mut out = vec![];
    for (name, t) in [
        ("pair", pair.clone()),
        ("nest", nest.clone()),
        ("color", color.clone()),
        ("shape", shape.clone()),
        ("own", Ty::Struct(OWN)),
        ("bytes", array(byte(), 3)),
        ("flags", array(Ty::Bool, 2)),
        ("rows", array(array(pair.clone(), 2), 3)),
        ("shapes", array(shape.clone(), 2)),
        ("maybe", option(nest.clone())),
        ("twice", option(option(byte()))),
        ("bits", option(Ty::Bool)),
        ("box", boxed(array(int(), 4))),
        ("words", array(Ty::Int(IntTy::I128), 0)),
        ("units", array(Ty::Unit, 2)),
    ] {
        // The well-formedness facts of parameter and result.
        out.push(told(&format!("wf_{name}"), t.clone(), |f| {
            let a = f.param("a", t, V);
            vec![ret(if ["own", "box"].contains(&name) { mov(a) } else { copy(a) })]
        }));
    }
    out.push(told("struct_literal", pair.clone(), |f| {
        let (a, b, t) = (f.param("a", int(), V), f.param("b", Ty::Bool, V), f.temp(pair.clone()));
        let r = f.result();
        f.ensures(s_eq(s_lift(s_field(r.clone(), 0, int())), at(f, a)));
        f.ensures(s_iff(s_field(r.clone(), 1, Ty::Bool), f.var(b)));
        f.ensures(s_eq(r, s_struct(PAIR, vec![f.var(a), f.var(b)])));
        vec![let_(t, Rvalue::Struct { ty: PAIR, fields: vec![copy(a), copy(b)] }), ret(copy(t))]
    }));
    out.push(told("fields", int(), |f| {
        let (n, t, u) = (f.param("n", nest.clone(), V), f.temp(int()), f.temp(int()));
        f.requires(s_field(s_field(f.var(n), 0, pair.clone()), 1, Ty::Bool));
        f.requires(s_lt(s_lift(s_field(s_field(f.var(n), 0, pair.clone()), 0, int())), s_int(5)));
        vec![let_(t, load(pl_field(n, &[0, 0]))), let_(u, bin(B::Add, copy(t), cint(1, I))), ret(copy(u))]
    }));
    out.push(told("field_write", nest.clone(), |f| {
        let (n, m, t) = (f.param("n", nest.clone(), V), f.local_mut("m", nest.clone()), f.temp(Ty::Bool));
        f.ensures(s_field(s_field(f.result(), 0, pair.clone()), 1, Ty::Bool));
        f.ensures(s_eq(s_field(f.result(), 1, array(byte(), 3)), s_old(s_field(f.var(n), 1, array(byte(), 3)))));
        vec![assign(pl(m), copy(n)), let_(t, use_(cbool(true))), assign(pl_field(m, &[0, 1]), copy(t)), ret(copy(m))]
    }));
    out.push(told("array_literal", array(int(), 3), |f| {
        let (a, t) = (f.param("a", int(), V), f.temp(array(int(), 3)));
        let r = f.result();
        f.ensures(s_eq(s_lift(s_index(s_view(r.clone()), s_int(1))), at(f, a)));
        f.ensures(s_eq(s_len(s_view(r)), s_int(3)));
        vec![let_(t, Rvalue::Array(vec![cint(0, I), copy(a), cint(-1, I)])), ret(copy(t))]
    }));
    out.push(told("repeat", array(byte(), 9), |f| {
        let (a, t) = (f.param("a", byte(), V), f.temp(array(byte(), 9)));
        let k = f.range_binder("k", s_int(0), s_int(9));
        let r = f.result();
        f.ensures(s_forall(vec![k.clone()], s_eq(s_lift(s_index(s_view(r.clone()), s_bound(&k))), at(f, a))));
        f.ensures(s_eq(r, s_repeat(f.var(a), 9)));
        vec![let_(t, Rvalue::Repeat { elem: copy(a), len: 9 }), ret(copy(t))]
    }));
    out.push(told("length", index(), |f| {
        let (a, t) = (f.param("a", array(byte(), 7), V), f.temp(index()));
        f.ensures(s_eq(s_lift(f.result()), s_len(s_view(f.var(a)))));
        vec![let_(t, Rvalue::Len(pl(a))), ret(copy(t))]
    }));
    out.push(told("read", byte(), |f| {
        let (a, i) = (f.param("a", array(byte(), 7), V), f.param("i", index(), V));
        let (k, t) = (f.temp(index()), f.temp(byte()));
        f.requires(s_lt(at(f, i), s_int(7)));
        f.ensures(s_eq(s_lift(f.result()), s_lift(s_index(s_view(f.var(a)), at(f, i)))));
        vec![bounds_check(k, copy(i), pl(a)), let_(t, load(pl_index(pl(a), k))), ret(copy(t))]
    }));
    out.push(told("read_constant", byte(), |f| {
        let (a, k, t) = (f.param("a", array(byte(), 7), V), f.temp(index()), f.temp(byte()));
        vec![bounds_check(k, cint(7, IntTy::Usize), pl(a)), let_(t, load(pl_index(pl(a), k))), ret(copy(t))]
    }));
    out.push(told("write", array(pair.clone(), 4), |f| {
        let (a, i, v) = (f.param("a", array(pair.clone(), 4), V), f.param("i", index(), V), f.param("v", int(), V));
        let (b, k) = (f.local_mut("b", array(pair.clone(), 4)), f.temp(index()));
        f.requires(s_lt(at(f, i), s_int(4)));
        let put = pl_index(pl(b), k);
        let mut field = put.clone();
        field.proj.push(Proj::Field(0));
        vec![assign(pl(b), copy(a)), bounds_check(k, copy(i), pl(b)), assign(field, copy(v)), ret(copy(b))]
    }));
    out.push(told("write_row", array(array(byte(), 2), 3), |f| {
        let (a, i, v) = (f.param("a", array(array(byte(), 2), 3), V), f.param("i", index(), V), f.param("v", byte(), V));
        let (b, k, j) = (f.local_mut("b", array(array(byte(), 2), 3)), f.temp(index()), f.temp(index()));
        f.requires(s_lt(at(f, i), s_int(2)));
        let row = pl_index(pl(b), k);
        f.ensures(s_eq(
            f.result(),
            s_old(f.var(a)),
        ));
        vec![
            assign(pl(b), copy(a)),
            bounds_check(k, copy(i), pl(b)),
            bounds_check(j, copy(i), row.clone()),
            assign(pl_index(row, j), copy(v)),
            ret(copy(b)),
        ]
    }));
    out.push(told("some", option(pair.clone()), |f| {
        let (a, t) = (f.param("a", pair.clone(), V), f.temp(option(pair.clone())));
        f.ensures(s_eq(f.result(), s_some(f.var(a))));
        vec![let_(t, Rvalue::Some(copy(a))), ret(copy(t))]
    }));
    out.push(told("none", option(byte()), |f| {
        let t = f.temp(option(byte()));
        f.ensures(s_eq(f.result(), s_none(byte())));
        vec![let_(t, Rvalue::None), ret(copy(t))]
    }));
    for k in 0..4 {
        out.push(told(&format!("variant_{k}"), shape.clone(), |f| {
            let (a, p, t) = (f.param("a", int(), V), f.param("p", pair.clone(), V), f.temp(shape.clone()));
            let o = f.temp(option(byte()));
            let args = [vec![], vec![copy(a)], vec![copy(a), cint(9, IntTy::U8)], vec![copy(p), copy(o)]][k as usize].clone();
            let mut code = vec![];
            if k == 3 {
                code.push(let_(o, Rvalue::None));
            }
            code.push(let_(t, variant(SHAPE, k, args)));
            code.push(ret(copy(t)));
            code
        }));
    }
    out.push(told("fieldless", color.clone(), |f| {
        let t = f.temp(color.clone());
        f.ensures(s_eq(f.result(), s_variant(COLOR, 2)));
        vec![let_(t, variant(COLOR, 2, vec![])), ret(copy(t))]
    }));
    for (name, t) in [("shape", shape.clone()), ("color", color.clone()), ("option", option(int()))] {
        out.push(told(&format!("tag_{name}"), Ty::Int(IntTy::U32), |f| {
            let (a, t) = (f.param("a", t, V), f.temp(Ty::Int(IntTy::U32)));
            vec![let_(t, tag(pl(a))), ret(copy(t))]
        }));
        }
    for k in 1..4 {
        out.push(told(&format!("payload_{k}"), if k == 3 { Ty::Bool } else { int() }, |f| {
            let a = f.param("a", shape.clone(), V);
            let t = f.temp(if k == 3 { Ty::Bool } else { int() });
            let mut q = pl_payload(pl(a), k, 0);
            if k == 3 {
                q.proj.push(Proj::Field(1));
            }
            vec![variant_check(pl(a), k), let_(t, load(q)), ret(copy(t))]
        }));
        out.push(told(&format!("payload_write_{k}"), shape.clone(), |f| {
            let (a, v) = (f.param("a", shape.clone(), V), f.param("v", int(), V));
            let b = f.local_mut("b", shape.clone());
            let mut q = pl_payload(pl(b), k, 0);
            if k == 3 {
                q.proj.push(Proj::Field(0));
            }
            vec![assign(pl(b), copy(a)), variant_check(pl(b), k), assign(q, copy(v)), ret(copy(b))]
        }));
    }
    out.push(told("option_payload", option(pair.clone()), |f| {
        let (a, v) = (f.param("a", option(pair.clone()), V), f.param("v", int(), V));
        let b = f.local_mut("b", option(pair.clone()));
        f.requires(s_ne(f.var(a), s_none(pair.clone())));
        let mut q = pl_payload(pl(b), 1, 0);
        q.proj.push(Proj::Field(0));
        vec![assign(pl(b), copy(a)), variant_check(pl(b), 1), assign(q, copy(v)), ret(copy(b))]
    }));
    out.push(told("option_none", Ty::Unit, |f| {
        let a = f.param("a", option(byte()), V);
        vec![variant_check(pl(a), 0), ret_unit()]
    }));
    out.push(told("color_check", Ty::Unit, |f| {
        let a = f.param("a", color.clone(), V);
        f.requires(s_eq(f.var(a), s_variant(COLOR, 1)));
        vec![variant_check(pl(a), 1), ret_unit()]
    }));
    out.push(told("equal", Ty::Bool, |f| {
        let (a, b) = (f.param("a", nest.clone(), V), f.param("b", nest.clone(), V));
        let (t, u, r) = (f.temp(Ty::Bool), f.temp(Ty::Bool), f.temp(Ty::Bool));
        f.ensures(s_iff(f.result(), s_eq(f.var(a), f.var(b))));
        vec![
            let_(t, bin(B::Eq, copy(a), copy(b))),
            let_(u, bin(B::Ne, copy(a), copy(b))),
            let_(r, bin(B::Ne, copy(t), copy(u))),
            ret(copy(r)),
        ]
    }));
    // Switch: each scrutinee type, wildcards, an arm that returns, payloads.
    out.push(told("switch_int", int(), |f| {
        let (a, x) = (f.param("a", int(), V), f.local_mut("x", int()));
        let set = |v| vec![assign(pl(x), cint(v, I))];
        vec![
            switch(copy(a), vec![
                (Pattern::Int("0".into()), set(1)),
                (Pattern::Int("-7".into()), vec![ret(cint(3, I))]),
                (Pattern::Int("12".into()), set(2)),
                (Pattern::Wildcard, vec![assign(pl(x), copy(a))]),
            ]),
            ret(copy(x)),
        ]
    }));
    out.push(told("switch_bool", int(), |f| {
        let (a, x) = (f.param("a", Ty::Bool, V), f.local_mut("x", int()));
        let set = |v| vec![assign(pl(x), cint(v, I))];
        vec![switch(copy(a), vec![(Pattern::Bool(false), set(1)), (Pattern::Bool(true), set(2))]), ret(copy(x))]
    }));
    out.push(told("switch_color", int(), |f| {
        let (a, x) = (f.param("a", color.clone(), V), f.local_mut("x", int()));
        let set = |v| vec![assign(pl(x), cint(v, I))];
        f.ensures(s_implies(s_eq(f.var(a), s_variant(COLOR, 0)), s_eq(s_lift(f.result()), s_int(5))));
        vec![
            switch(copy(a), vec![(Pattern::Variant(2), set(1)), (Pattern::Variant(0), set(5)), (Pattern::Variant(1), vec![unreachable()])]),
            ret(copy(x)),
        ]
    }));
    out.push(told("switch_option", int(), |f| {
        let (a, x, y) = (f.param("a", option(int()), V), f.local("x", int()), f.local_mut("y", int()));
        vec![
            switch(copy(a), vec![
                (Pattern::Some(Some(x)), vec![assign(pl(y), copy(x))]),
                (Pattern::None, vec![assign(pl(y), cint(0, I))]),
            ]),
            ret(copy(y)),
        ]
    }));
    out.push(told("switch_ignored", int(), |f| {
        let (a, y) = (f.param("a", option(pair.clone()), V), f.local_mut("y", int()));
        vec![
            switch(copy(a), vec![(Pattern::None, vec![ret(cint(0, I))]), (Pattern::Some(None), vec![assign(pl(y), cint(4, I))])]),
            ret(copy(y)),
        ]
    }));
    out.push(told("switch_bind", int(), |f| {
        let a = f.param("a", shape.clone(), V);
        let (w, h, l) = (f.local("w", int()), f.local("h", byte()), f.local("l", int()));
        let (p, x) = (f.local("p", pair.clone()), f.local_mut("x", int()));
        let t = f.temp(int());
        vec![
            switch(copy(a), vec![
                (Pattern::Bind { variant: 1, binds: vec![Some(l)] }, vec![assign(pl(x), copy(l))]),
                (Pattern::Bind { variant: 2, binds: vec![Some(w), Some(h)] }, vec![let_(t, cast(copy(h), I)), assign(pl(x), copy(t))]),
                (Pattern::Bind { variant: 3, binds: vec![Some(p), None] }, vec![ret(cint(2, I))]),
                (Pattern::Wildcard, vec![assign(pl(x), cint(0, I))]),
            ]),
            ret(copy(x)),
        ]
    }));
    out.push(told("switch_dead", int(), |f| {
        let a = f.param("a", Ty::Bool, V);
        vec![switch(copy(a), vec![(Pattern::Bool(true), vec![ret(cint(1, I))]), (Pattern::Bool(false), vec![ret(cint(2, I))])])]
    }));
    out.push(told("switch_loop", index(), |f| {
        let a = f.param("a", array(option(byte()), 5), V);
        let (i, x, n) = (f.local_mut("i", index()), f.local("x", byte()), f.local_mut("n", index()));
        let (c, k, e, t, u) = (f.temp(Ty::Bool), f.temp(index()), f.temp(option(byte())), f.temp(index()), f.temp(index()));
        let inv = vec![s_le(at(f, i), s_int(5)), s_le(at(f, n), at(f, i))];
        f.ensures(s_le(s_lift(f.result()), s_int(5)));
        let body = vec![
            bounds_check(k, copy(i), pl(a)),
            let_(e, load(pl_index(pl(a), k))),
            let_(t, bin(B::Add, copy(i), cint(1, IntTy::Usize))),
            assign(pl(i), copy(t)),
            switch(copy(e), vec![
                (Pattern::Some(Some(x)), vec![let_(u, bin(B::Add, copy(n), cint(1, IntTy::Usize))), assign(pl(n), copy(u))]),
                (Pattern::None, vec![continue_(0)]),
            ]),
        ];
        let measure = vec![s_sub(s_int(5), at(f, i))];
        vec![
            assign(pl(i), cint(0, IntTy::Usize)),
            assign(pl(n), cint(0, IntTy::Usize)),
            while_(vec![let_(c, bin(B::Lt, copy(i), cint(5, IntTy::Usize)))], copy(c), inv, measure, body),
            ret(copy(n)),
        ]
    }));
    // Boxes enter as parameters.
    out.push(told("unbox", pair.clone(), |f| {
        let (b, t) = (f.param("b", boxed(pair.clone()), V), f.temp(pair.clone()));
        f.ensures(s_eq(s_field(f.result(), 0, int()), s_field(f.var(b), 0, int())));
        vec![let_(t, unbox(b)), ret(copy(t))]
    }));
    out.push(told("deref", int(), |f| {
        let (b, t) = (f.param("b", boxed(pair.clone()), V), f.temp(int()));
        let mut q = pl_deref(pl(b));
        q.proj.push(Proj::Field(0));
        vec![let_(t, load(q)), drop_(pl(b)), ret(copy(t))]
    }));
    out.push(told("deref_write", boxed(pair.clone()), |f| {
        let (b, v) = (f.param("b", boxed(pair.clone()), V), f.param("v", int(), V));
        let c = f.local_mut("c", boxed(pair.clone()));
        let mut q = pl_deref(pl(c));
        q.proj.push(Proj::Field(0));
        vec![assign(pl(c), mov(b)), assign(q, copy(v)), ret(mov(c))]
    }));
    out.push(told("own_field", int(), |f| {
        let (o, t) = (f.param("o", Ty::Struct(OWN), V), f.temp(int()));
        vec![let_(t, load(pl_deref(pl_field(o, &[0])))), drop_(pl(o)), ret(copy(t))]
    }));
    out.push(told("own_build", Ty::Struct(OWN), |f| {
        let (b, n, t) = (f.param("b", boxed(int()), V), f.param("n", int(), V), f.temp(Ty::Struct(OWN)));
        f.ensures(s_eq(s_lift(s_field(f.result(), 1, int())), s_int(3)));
        vec![let_(t, Rvalue::Struct { ty: OWN, fields: vec![mov(b), copy(n)] }), ret(mov(t))]
    }));
    out.push(told("own_drop_part", int(), |f| {
        let (o, b) = (f.param("o", Ty::Struct(OWN), V), f.param("b", boxed(int()), V));
        let (m, t) = (f.local_mut("m", Ty::Struct(OWN)), f.temp(int()));
        vec![
            assign(pl(m), mov(o)),
            drop_(pl_field(m, &[0])),
            assign(pl_field(m, &[0]), mov(b)),
            let_(t, load(pl_deref(pl_field(m, &[0])))),
            drop_(pl(m)),
            ret(copy(t)),
        ]
    }));
    out.push(told("option_box", int(), |f| {
        let (o, b, x, t) = (f.param("o", option(boxed(int())), V), f.local("b", boxed(int())), f.local_mut("x", int()), f.temp(int()));
        vec![
            switch(mov(o), vec![
                (Pattern::Bind { variant: 1, binds: vec![Some(b)] }, vec![let_(t, unbox(b)), assign(pl(x), copy(t))]),
                (Pattern::None, vec![assign(pl(x), cint(0, I))]),
            ]),
            ret(copy(x)),
        ]
    }));
    // Loops over arrays with quantified invariants.
    out.push(fill());
    out.push(pick());
    out.push(area());
    // Quantifiers and sequence expressions.
    out.push(told("unpack", boxed(int()), |f| {
        let (a, t) = (f.param("a", Ty::Struct(CELL), V), f.temp(boxed(int())));
        vec![let_(t, Rvalue::Unpack(mov(a))), ret(mov(t))]
    }));
    out.push(told("repack", Ty::Struct(CELL), |f| {
        let (a, t) = (f.param("a", Ty::Struct(CELL), V), f.temp(boxed(int())));
        let u = f.temp(Ty::Struct(CELL));
        vec![let_(t, Rvalue::Unpack(mov(a))), let_(u, Rvalue::Struct { ty: CELL, fields: vec![mov(t)] }), ret(mov(u))]
    }));
    out.push(told("quantifiers", Ty::Unit, |f| {
        let (a, n) = (f.param("a", array(int(), 6), V), f.param("n", index(), V));
        let seq = |f: &FnBuilder| s_view(f.var(a));
        let all = s_len(seq(f));
        let (i, j) = (f.range_binder("i", s_int(0), all), f.range_binder("j", s_int(0), s_int(6)));
        let less = s_implies(s_lt(s_bound(&i), s_bound(&j)), s_le(s_lift(s_index(seq(f), s_bound(&i))), s_lift(s_index(seq(f), s_bound(&j)))));
        f.requires(s_forall(vec![i, j], less));
        let k = f.range_binder("k", s_int(0), s_int(6));
        f.requires(s_exists(vec![k.clone()], s_eq(s_lift(s_index(seq(f), s_bound(&k))), s_lift(f.var(n)))));
        let (b, m) = (f.binder("b", byte()), f.binder("m", Ty::MathInt));
        f.ensures(s_forall(vec![b.clone()], s_exists(vec![m.clone()], s_lt(s_lift(s_bound(&b)), s_bound(&m)))));
        let (p, q) = (f.binder("p", pair.clone()), f.binder("q", Ty::Bool));
        f.ensures(s_forall(vec![p.clone(), q.clone()], s_or(s_bound(&q), s_ge(s_lift(s_field(s_bound(&p), 0, int())), s_min_int()))));
        let o = f.binder("o", option(array(byte(), 2)));
        f.ensures(s_not(s_exists(vec![o.clone()], s_ne(s_bound(&o), s_bound(&o)))));
        vec![ret_unit()]
    }));
    out.push(told("sequences", Ty::Unit, |f| {
        let a = f.param("a", array(int(), 6), V);
        let seq = |f: &FnBuilder| s_view(f.var(a));
        let d = f.binder("d", Ty::MathInt);
        f.requires(s_ne(s_update(seq(f), s_int(2), s_mint(7, I)), seq(f)));
        f.requires(s_let(d.clone(), s_lift(s_index(seq(f), s_int(0))), s_lt(s_bound(&d), s_lift(s_index(s_update(seq(f), s_int(6), s_mint(1, I)), s_int(3))))));
        f.ensures(s_ne(s_empty(int()), s_seq(int(), vec![s_mint(1, I), s_mint(2, I)])));
        f.ensures(s_eq(s_len(s_seq(int(), vec![s_mint(1, I)])), s_int(1)));
        f.ensures(s_lt(s_lift(s_if(s_eq(seq(f), seq(f)), s_mint(1, I), s_mint(2, I))), s_int(3)));
        let k = f.range_binder("k", s_int(0), s_int(6));
        let some = s_forall(vec![k.clone()], s_ge(s_lift(s_index(seq(f), s_bound(&k))), s_int(0)));
        f.ensures(s_lt(s_if(some, s_int(1), s_int(2)), s_int(3)));
        vec![ret_unit()]
    }));
    out
}

fn s_min_int() -> Spec {
    s_lift(s_min(I))
}

/// The aggregate programs of `DataGoalInstance.lean`.
fn fill() -> Func {
    let four = array(int(), 4);
    case("fill", four.clone(), |f| {
        let v = f.param("v", int(), V);
        let (a, i) = (f.local_mut("a", four.clone()), f.local_mut("i", index()));
        let (c, k, t, u) = (f.temp(Ty::Bool), f.temp(index()), f.temp(index()), f.temp(four.clone()));
        let at = |f: &FnBuilder, l| s_lift(f.var(l));
        let upto = |f: &mut FnBuilder, a: Spec, n: Spec| {
            let k = f.range_binder("k", s_int(0), n);
            let v = f.var(v);
            s_forall(vec![k.clone()], s_eq(s_index(s_view(a), s_bound(&k)), v))
        };
        let r = f.result();
        let all = upto(f, r, s_int(4));
        f.ensures(all);
        let (done, x) = (at(f, i), f.var(a));
        let inv = vec![s_le(done.clone(), s_int(4)), upto(f, x, done.clone())];
        let body = vec![
            bounds_check(k, copy(i), pl(a)),
            assign(pl_index(pl(a), k), copy(v)),
            let_(t, bin(BinOp::Add, copy(i), cint(1, IntTy::Usize))),
            assign(pl(i), copy(t)),
        ];
        vec![
            let_(u, Rvalue::Repeat { elem: cint(0, I), len: 4 }),
            assign(pl(a), copy(u)),
            assign(pl(i), cint(0, IntTy::Usize)),
            while_(vec![let_(c, bin(BinOp::Lt, copy(i), cint(4, IntTy::Usize)))], copy(c), inv, vec![s_sub(s_int(4), done)], body),
            ret(copy(a)),
        ]
    })
}

fn pick() -> Func {
    case("pick", int(), |f| {
        let (a, i) = (f.param("a", array(int(), 4), V), f.param("i", index(), V));
        let (k, t) = (f.temp(index()), f.temp(int()));
        vec![bounds_check(k, copy(i), pl(a)), let_(t, load(pl_index(pl(a), k))), ret(copy(t))]
    })
}

fn area() -> Func {
    let shape = Ty::Enum(SHAPE);
    case("area", option(int()), |f| {
        let s = f.param("s", shape, V);
        let (w, x) = (f.local("w", int()), f.local_mut("x", option(int())));
        let (t, u) = (f.temp(option(int())), f.temp(option(int())));
        let line = f.binder("k", int());
        let is = Spec::new(SpecKind::Variant(SHAPE, 1, vec![s_bound(&line)]), Ty::Enum(SHAPE), makoto_base::Span::DUMMY);
        f.ensures(s_forall(vec![line.clone()], s_implies(s_eq(f.var(s), is), s_eq(f.result(), s_some(s_bound(&line))))));
        let tag = Spec::new(SpecKind::Tag(Box::new(f.var(s))), Ty::MathInt, makoto_base::Span::DUMMY);
        f.ensures(s_implies(s_ne(tag, s_int(1)), s_eq(f.result(), s_none(int()))));
        vec![
            switch(copy(s), vec![
                (Pattern::Bind { variant: 1, binds: vec![Some(w)] }, vec![let_(t, Rvalue::Some(copy(w))), assign(pl(x), copy(t))]),
                (Pattern::Wildcard, vec![let_(u, Rvalue::None), assign(pl(x), copy(u))]),
            ]),
            ret(copy(x)),
        ]
    })
}

/// Accepted programs outside the fragment. Lean must give no obligations.
fn outside() -> Vec<(&'static str, Program)> {
    let mut out = vec![];
    let mut add = |name, f: Func| out.push((name, assemble(vec![f])));
    add("assertion_by", case("f", Ty::Unit, |f| {
        let a = f.param("a", int(), V);
        let e = s_le(s_lift(f.var(a)), s_lift(f.var(a)));
        vec![ghost(GhostKind::AssertBy { prop: e, steps: vec![] }), ret_unit()]
    }));
    add("push", case("f", Ty::Unit, |f| {
        let a = f.param("a", array(int(), 4), V);
        f.ensures(s_eq(s_len(s_push(s_view(f.var(a)), s_mint(1, I))), s_int(5)));
        vec![ret_unit()]
    }));
    add("concat", case("f", Ty::Unit, |f| {
        let a = f.param("a", array(int(), 4), V);
        f.ensures(s_eq(s_len(s_concat(s_view(f.var(a)), s_view(f.var(a)))), s_int(8)));
        vec![ret_unit()]
    }));
    add("sequence_binder", case("f", Ty::Unit, |f| {
        let b = f.binder("s", Ty::Seq(Box::new(int())));
        f.ensures(s_exists(vec![b.clone()], s_eq(s_len(s_bound(&b)), s_int(1))));
        vec![ret_unit()]
    }));
    // Two exclusive loans of one local. Their places would have to be compared.
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    let id = b.add_fn(case("g", Ty::Unit, |f| {
        let (_, _) = (f.param("a", int(), ParamMode::RefMut), f.param("c", Ty::Bool, ParamMode::RefMut));
        vec![ret_unit()]
    }));
    b.add_fn(case("f", Ty::Unit, |f| {
        let (q, x) = (f.param("q", Ty::Struct(PAIR), V), f.local_mut("x", Ty::Struct(PAIR)));
        vec![assign(pl(x), copy(q)), call(None, id, vec![Arg::Mut(pl_field(x, &[0])), Arg::Mut(pl_field(x, &[1]))]), ret_unit()]
    }));
    let mut main = FnBuilder::new(M, "main", Ty::Unit);
    main.public();
    let entry = b.add_fn(main.finish(vec![ret_unit()]));
    b.set_entry(entry);
    out.push(("loan", b.finish()));
    let mut b = ProgramBuilder::new("goals");
    let small = b.add_refine(M, "Small", int(), s_lt(s_lift(s_self(int())), s_int(9)));
    b.add_fn(case("f", Ty::Refined(small), |f| {
        let a = f.param("a", Ty::Refined(small), V);
        vec![ret(copy(a))]
    }));
    let mut main = FnBuilder::new(M, "main", Ty::Unit);
    main.public();
    let entry = b.add_fn(main.finish(vec![ret_unit()]));
    b.set_entry(entry);
    out.push(("refined", b.finish()));
    out
}

const LIMIT: usize = 60_000;

fn length(f: &Func) -> usize {
    assemble(vec![f.clone()]).to_canonical_json().unwrap().len()
}

/// Programs of moderate size. Lean reads each as one list of bytes.
struct Batches<'a> {
    folder: &'a Path,
    name: &'a str,
    waiting: Vec<Func>,
    size: usize,
    count: usize,
    goals: usize,
}

impl Batches<'_> {
    fn add(&mut self, f: Func) {
        let size = length(&f);
        assert!(size < LIMIT, "{} is too long", f.name);
        if self.size + size > LIMIT {
            self.flush();
        }
        self.size += size;
        self.waiting.push(f);
    }
    fn flush(&mut self) {
        if !self.waiting.is_empty() {
            let p = assemble(std::mem::take(&mut self.waiting));
            self.goals += observe(self.folder, &format!("{}_{:03}", self.name, self.count), &p);
            self.count += 1;
            self.size = 0;
        }
    }
}

fn assemble(fs: Vec<Func>) -> Program {
    let mut b = ProgramBuilder::new("goals");
    types(&mut b);
    for f in fs {
        b.add_fn(f);
    }
    let mut main = FnBuilder::new(M, "main", Ty::Unit);
    main.public();
    let id = b.add_fn(main.finish(vec![ret_unit()]));
    b.set_entry(id);
    b.finish()
}

fn main() {
    let folder = env::args().nth(1).unwrap();
    let folder = Path::new(&folder);
    let mut total = observe(folder, "instance", &assemble(vec![product(), next(), fill(), area(), pick()]));
    total += observe(folder, "instance_calls", &chain(true));
    total += observe(folder, "instance_loose", &chain(false));
    total += observe(folder, "instance_lent", &lent());
    total += observe(folder, "instance_grown", &grown());
    total += observe(folder, "instance_stated", &stated());
    total += observe(folder, "instance_rows", &rows());
    let mut dice = Dice(20_261_222);
    let count = if env::args().nth(2).is_some_and(|x| x == "directed") { 0 } else { 480 };
    let random = (0..count).map(|i| generate(&format!("f{i}"), &mut dice, false)).collect();
    let mixed = (0..count).map(|i| generate(&format!("g{i}"), &mut dice, true)).filter(|f| length(f) < LIMIT).collect();
    let owned = (0..count / 2).map(|i| owners(&format!("h{i}"), &mut dice)).collect();
    let families = [("aggregate", aggregates()), ("case", directed()), ("table", table()), ("scalar", random), ("mixed", mixed), ("owned", owned)];
    for (name, fs) in families {
        let mut batches = Batches { folder, name, waiting: vec![], size: 0, count: 0, goals: 0 };
        for f in fs {
            batches.add(f);
        }
        batches.flush();
        total += batches.goals;
    }
    total += observe(folder, "calls", &calls());
    for i in 0..count / 4 {
        let p = network(&mut dice, i % 2 == 0, 0);
        if p.to_canonical_json().unwrap().len() < LIMIT {
            total += observe(folder, &format!("network_{i:03}"), &p);
        }
    }
    total += observe(folder, "loans", &loans());
    let mut dice = Dice(20_261_224);
    for i in 0..count / 4 {
        let p = network(&mut dice, i % 4 != 3, 1);
        if p.to_canonical_json().unwrap().len() < LIMIT {
            total += observe(folder, &format!("lent_{i:03}"), &p);
        }
    }
    total += observe(folder, "changes", &changes());
    let mut dice = Dice(20_261_225);
    for i in 0..count / 4 {
        let p = network(&mut dice, i % 4 != 3, 2);
        if p.to_canonical_json().unwrap().len() < LIMIT {
            total += observe(folder, &format!("given_{i:03}"), &p);
        }
    }
    total += observe(folder, "slices", &slices(true));
    total += observe(folder, "slices_narrow", &slices(false));
    for (i, p) in limits().iter().enumerate() {
        total += observe(folder, &format!("limits_{i:02}"), p);
    }
    let mut dice = Dice(20_261_227);
    for i in 0..count / 4 {
        let p = network(&mut dice, i % 4 != 3, 3);
        if p.to_canonical_json().unwrap().len() < LIMIT {
            total += observe(folder, &format!("sliced_{i:03}"), &p);
        }
    }
    total += observe(folder, "contracts", &contracts());
    let mut dice = Dice(20_261_226);
    for i in 0..count / 4 {
        let mut b = ProgramBuilder::new("goals");
        types(&mut b);
        let words = words(&mut b);
        let mut fs: Vec<_> = (0..5).map(|j| generate(&format!("s{j}"), &mut dice, j % 2 == 1)).collect();
        let mut speech = Speech { dice: &mut dice, words, bound: 100_000 };
        fs.iter_mut().for_each(|f| speech.function(f));
        for f in fs {
            if length(&f) < LIMIT / 4 {
                b.add_fn(f);
            }
        }
        let mut main = FnBuilder::new(M, "main", Ty::Unit);
        main.public();
        let entry = b.add_fn(main.finish(vec![ret_unit()]));
        b.set_entry(entry);
        total += observe(folder, &format!("spoken_{i:03}"), &b.finish());
    }
    for (name, p) in outside() {
        check(name, &p);
        fs::write(folder.join(format!("outside_{name}.json")), p.to_canonical_json().unwrap()).unwrap();
    }
    println!("{total} goals");
}
