//! Rules version 2 (ch. 04 §9) on hand-built Core: the goal shapes of each new rule, and its
//! qualification (plan §4.2, AGENTS.md) — a supported goal (valid over a small domain), a
//! false goal (a counterexample that satisfies every hypothesis), and malformed Core (refused).
//!
//! These programs use 0.2 constructs that the current validator refuses ("not supported in
//! 0.1") until lane L5 lands, so they enter through the crate-internal path after the
//! validator: [`crate::enumerate::admit`] then [`crate::enumerate::enumerate_validated_with`].
//! Every hypothesis is also evaluated on concrete executions, so that a goal cannot be
//! valid only because its hypotheses are contradictory.

use super::*;
use crate::model::{Obligations, Rules};
use makoto_validate::build::*;
use num_bigint::BigInt;

const U32: IntTy = IntTy::U32;

fn u32t() -> Ty {
    Ty::Int(U32)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

fn v2(p: &Program) -> R<Obligations> {
    crate::enumerate::admit(p, Rules::V2).map_err(|mut d| d.remove(0))?;
    crate::enumerate::enumerate_validated_with(p, Rules::V2)
}

fn ok(p: &Program) -> Obligations {
    v2(p).unwrap_or_else(|d| panic!("{d:#?}"))
}

fn statements(p: &Program, obs: &Obligations) -> crate::emit::LeanBundle {
    crate::emit::emit(p, obs).unwrap_or_else(|d| panic!("{d:#?}"))
}

fn goal<'a>(obs: &'a Obligations, class: Class, nth: usize) -> &'a Obligation {
    obs.list.iter().filter(|o| o.class == class).nth(nth).unwrap_or_else(|| panic!("no {class:?} goal #{nth}: {:?}", ids(obs)))
}

fn ids(obs: &Obligations) -> Vec<(String, &'static str)> {
    obs.list.iter().map(|o| (o.id.clone(), o.class.as_str())).collect()
}

// -------------------------------------------------------------------------------------------
// A small evaluator: Int, Bool and enum values, enough for the goals below.

#[derive(Clone, Debug, PartialEq)]
enum V {
    I(BigInt),
    B(bool),
    E(u32, Vec<V>),
    L(Vec<V>),
    S(BTreeMap<String, V>),
}

/// `Int.toNat`, as a `usize`.
fn to_nat(n: &BigInt) -> usize {
    use num_traits::ToPrimitive;
    if n.sign() == num_bigint::Sign::Minus {
        0
    } else {
        n.to_usize().unwrap_or(usize::MAX)
    }
}

struct Cx {
    /// `v_<Variant>` to its index, for the enums of the program.
    ctors: BTreeMap<String, u32>,
    /// The integers of the small domain.
    ints: std::ops::RangeInclusive<i32>,
    /// The longest list of the small domain (elements 0 and 1).
    max_len: usize,
}

impl Cx {
    fn new(p: &Program) -> Cx {
        let mut ctors = BTreeMap::new();
        for t in &p.types {
            if let TypeDef::Enum(e) = t {
                for (k, v) in e.variants.iter().enumerate() {
                    ctors.insert(format!("v_{v}"), k as u32);
                }
            }
        }
        Cx { ctors, ints: -1..=3, max_len: 2 }
    }

    /// The same, with integers `0..=2` only (for goals with many list binders).
    fn narrow(p: &Program) -> Cx {
        Cx { ints: 0..=2, ..Cx::new(p) }
    }

    /// The same as [`Cx::new`], with lists of length at most 1.
    fn short(p: &Program) -> Cx {
        Cx { max_len: 1, ..Cx::new(p) }
    }

    fn ev(&self, t: &Term, env: &BTreeMap<Bid, V>) -> V {
        use V::*;
        let int = |v: V| match v {
            I(n) => n,
            other => panic!("not an integer: {other:?} in {t:?}"),
        };
        let boolean = |v: V| match v {
            B(b) => b,
            other => panic!("not a truth value: {other:?} in {t:?}"),
        };
        match t {
            Term::Var(id) => env.get(id).cloned().unwrap_or_else(|| panic!("unassigned binder #{id}")),
            Term::Int(n) | Term::Nat(n) => I(n.clone()),
            Term::True | Term::BTrue => B(true),
            Term::False | Term::BFalse => B(false),
            Term::Not(a) | Term::BNot(a) => B(!boolean(self.ev(a, env))),
            Term::Neg(a) => I(-int(self.ev(a, env))),
            Term::Ite(c, a, b) => {
                if boolean(self.ev(c, env)) {
                    self.ev(a, env)
                } else {
                    self.ev(b, env)
                }
            }
            Term::Ctor { variant, .. } => E(self.ctors[variant], Vec::new()),
            Term::Infix(op, a, b) => {
                let (x, y) = (self.ev(a, env), self.ev(b, env));
                match op {
                    Op::Eq => B(x == y),
                    Op::Ne => B(x != y),
                    Op::And => B(boolean(x) && boolean(y)),
                    Op::Or => B(boolean(x) || boolean(y)),
                    Op::Imp => B(!boolean(x) || boolean(y)),
                    Op::Iff => B(boolean(x) == boolean(y)),
                    Op::Add => I(int(x) + int(y)),
                    Op::Sub => I(int(x) - int(y)),
                    Op::Mul => I(int(x) * int(y)),
                    Op::Lt => B(int(x) < int(y)),
                    Op::Le => B(int(x) <= int(y)),
                    Op::Gt => B(int(x) > int(y)),
                    Op::Ge => B(int(x) >= int(y)),
                    Op::Div | Op::Mod => panic!("division in a test goal"),
                }
            }
            Term::App(h, args) => {
                let xs: Vec<V> = args.iter().map(|a| self.ev(a, env)).collect();
                let list = |v: &V| match v {
                    L(xs) => xs.clone(),
                    other => panic!("not a list: {other:?}"),
                };
                match &**h {
                    Term::Const("decide") => xs[0].clone(),
                    Term::Const("Makoto.Seq.len") => I(list(&xs[0]).len().into()),
                    Term::Const("Makoto.Seq.get") => {
                        let l = list(&xs[0]);
                        let k = int(xs[1].clone());
                        l.get(to_nat(&k)).filter(|_| k.sign() != num_bigint::Sign::Minus).cloned().unwrap_or(I(0.into()))
                    }
                    Term::Const("Makoto.V2.list_set") => {
                        let mut l = list(&xs[0]);
                        let k = int(xs[1].clone());
                        if k.sign() != num_bigint::Sign::Minus && to_nat(&k) < l.len() {
                            l[to_nat(&k)] = xs[2].clone();
                        }
                        L(l)
                    }
                    Term::Const("Makoto.V2.list_slice") => {
                        let l = list(&xs[0]);
                        let (lo, hi) = (int(xs[1].clone()), int(xs[2].clone()));
                        L(l.into_iter().skip(to_nat(&lo)).take(to_nat(&(hi - lo))).collect())
                    }
                    Term::Const("Makoto.V2.list_splice") => {
                        let l = list(&xs[0]);
                        let (lo, hi) = (to_nat(&int(xs[1].clone())), to_nat(&int(xs[2].clone())));
                        let mut out: Vec<V> = l.iter().take(lo).cloned().collect();
                        out.extend(list(&xs[3]));
                        out.extend(l.iter().skip(hi).cloned());
                        L(out)
                    }
                    Term::Ctor { variant, .. } => E(self.ctors[variant], xs),
                    // An uninterpreted host function (§9.12 H4): one fixed interpretation that
                    // separates inputs by their first element and writes one byte.
                    Term::Const(c) if c.starts_with("Makoto.V2.Host.") => {
                        let first = xs.iter().find_map(|x| match x {
                            L(l) => Some(l.first().cloned().unwrap_or(I(0.into()))),
                            _ => None,
                        });
                        L(vec![first.unwrap_or(I(0.into()))])
                    }
                    Term::Const(c) if c.contains(".tag_") => match &xs[0] {
                        E(k, _) => I((*k).into()),
                        other => panic!("tag of {other:?}"),
                    },
                    Term::Const(c) if c.contains(".field_") => {
                        let parts: Vec<&str> = c.rsplitn(3, '_').collect();
                        let (i, k): (usize, u32) = (parts[0].parse().unwrap(), parts[1].parse().unwrap());
                        match &xs[0] {
                            E(kk, fs) if *kk == k => fs[i].clone(),
                            // Off its variant a projector is the carrier default; the tests
                            // use integer payloads only.
                            E(..) => I(0.into()),
                            other => panic!("projection of {other:?}"),
                        }
                    }
                    other => panic!("unsupported head {other:?}"),
                }
            }
            // A guarded quantifier over the integers: every goal below bounds it by a list
            // length of at most 2, so a window of integers around that decides it.
            Term::Forall(bv, Carrier::Int, body) | Term::Exists(bv, Carrier::Int, body) => {
                let all = matches!(t, Term::Forall(..));
                let mut env2 = env.clone();
                let mut acc = all;
                for k in -3..=6 {
                    env2.insert(bv.id, I(k.into()));
                    let v = boolean(self.ev(body, &env2));
                    acc = if all { acc && v } else { acc || v };
                }
                B(acc)
            }
            Term::Unit => I(0.into()),
            Term::StructLit(_, fs) => S(fs.iter().map(|(f, x)| (f.clone(), self.ev(x, env))).collect()),
            Term::Proj(e, f) => match self.ev(e, env) {
                S(fs) => fs.get(f).cloned().unwrap_or_else(|| panic!("no field {f}")),
                other => panic!("projection of {other:?}"),
            },
            Term::StructUpdate(e, f, x) => match self.ev(e, env) {
                S(mut fs) => {
                    fs.insert(f.clone(), self.ev(x, env));
                    S(fs)
                }
                other => panic!("update of {other:?}"),
            },
            Term::ListLit(_, xs) => L(xs.iter().map(|x| self.ev(x, env)).collect()),
            other => panic!("unsupported term {other:?}"),
        }
    }

    /// Whether every hypothesis holds, and whether the claim holds, under an assignment by
    /// spelling.
    fn check(&self, g: &Goal, assignment: &[(&str, V)]) -> (bool, bool) {
        let env = self.env(g, assignment);
        let hyps = g.hyps.iter().all(|h| self.ev(&h.term, &env) == V::B(true));
        (hyps, self.ev(&g.claim, &env) == V::B(true))
    }

    fn env(&self, g: &Goal, assignment: &[(&str, V)]) -> BTreeMap<Bid, V> {
        let mut env = BTreeMap::new();
        for b in &g.binders {
            if let Some((_, v)) = assignment.iter().find(|(n, _)| *n == b.bv.spelling()) {
                env.insert(b.bv.id, v.clone());
            }
        }
        env
    }

    /// A counterexample over a small domain (integers −1..=3, both truth values, enum
    /// values with payloads in 0..=1, short lists over {0, 1}), if there is one. A binder
    /// that a hypothesis `x = t` defines from other binders is computed, not enumerated:
    /// every assignment that satisfies the hypotheses satisfies that equation. The search
    /// assigns the other binders in order and checks each hypothesis as soon as its binders
    /// have values, so it is exhaustive over the domain without visiting every assignment.
    fn counterexample(&self, p: &Program, g: &Goal) -> Option<Vec<(String, V)>> {
        let ids: BTreeSet<Bid> = g.binders.iter().map(|b| b.bv.id).collect();
        let mut defined: Vec<(Bid, &Term, BTreeSet<Bid>)> = Vec::new();
        let mut is_defined = BTreeSet::new();
        let mut pinned = BTreeSet::new();
        for h in &g.hyps {
            let Term::Infix(Op::Eq, l, r) = &h.term else { continue };
            let Term::Var(x) = &**l else { continue };
            if !ids.contains(x) || is_defined.contains(x) || pinned.contains(x) {
                continue;
            }
            let deps: BTreeSet<Bid> = var_ids(r).intersection(&ids).copied().collect();
            if deps.contains(x) {
                continue;
            }
            pinned.extend(deps.iter().copied().filter(|d| !is_defined.contains(d)));
            defined.push((*x, &**r, deps));
            is_defined.insert(*x);
        }
        let free: Vec<&GoalBinder> = g.binders.iter().filter(|b| !is_defined.contains(&b.bv.id)).collect();
        // The search depth at which each binder has its value.
        let mut depth: BTreeMap<Bid, usize> = free.iter().enumerate().map(|(k, b)| (b.bv.id, k + 1)).collect();
        for (x, _, deps) in &defined {
            let d = deps.iter().map(|v| depth[v]).max().unwrap_or(0);
            depth.insert(*x, d);
        }
        let at = |t: &Term| var_ids(t).intersection(&ids).map(|v| depth[v]).max().unwrap_or(0);
        let mut checks: Vec<Vec<&Term>> = vec![Vec::new(); free.len() + 1];
        for h in &g.hyps {
            checks[at(&h.term)].push(&h.term);
        }
        let mut computes: Vec<Vec<(Bid, &Term)>> = vec![Vec::new(); free.len() + 1];
        for (x, t, _) in &defined {
            computes[depth[x]].push((*x, *t));
        }
        let domains: Vec<Vec<V>> = free.iter().map(|b| self.domain(p, &b.carrier)).collect();
        let mut env: BTreeMap<Bid, V> = BTreeMap::new();
        let found = self.search(0, &free, &domains, &computes, &checks, &g.claim, &mut env);
        found.then(|| g.binders.iter().map(|b| (b.bv.spelling().to_string(), env[&b.bv.id].clone())).collect())
    }

    /// Depth-first search for an assignment of `free[level..]` that satisfies every check and
    /// falsifies `claim`; on success `env` holds it.
    #[allow(clippy::too_many_arguments)]
    fn search(&self, level: usize, free: &[&GoalBinder], domains: &[Vec<V>], computes: &[Vec<(Bid, &Term)>], checks: &[Vec<&Term>], claim: &Term, env: &mut BTreeMap<Bid, V>) -> bool {
        let settle = |env: &mut BTreeMap<Bid, V>, k: usize| {
            for (x, t) in &computes[k] {
                let v = self.ev(t, env);
                env.insert(*x, v);
            }
            checks[k].iter().all(|h| self.ev(h, env) == V::B(true))
        };
        if level == 0 && !settle(env, 0) {
            return false;
        }
        if level == free.len() {
            return self.ev(claim, env) != V::B(true);
        }
        for v in &domains[level] {
            env.insert(free[level].bv.id, v.clone());
            if settle(env, level + 1) && self.search(level + 1, free, domains, computes, checks, claim, env) {
                return true;
            }
        }
        false
    }

    fn domain(&self, p: &Program, c: &Carrier) -> Vec<V> {
        match c {
            Carrier::Int => self.ints.clone().map(|n: i32| V::I(n.into())).collect(),
            Carrier::Bool => vec![V::B(false), V::B(true)],
            Carrier::Unit => vec![V::I(0.into())],
            Carrier::List(e) if **e == Carrier::Int => {
                let mut vs = vec![vec![]];
                let mut last = vec![vec![]];
                for _ in 0..self.max_len {
                    last = last.iter().flat_map(|l: &Vec<V>| (0..2).map(move |a| [l.clone(), vec![i(a)]].concat())).collect();
                    vs.extend(last.clone());
                }
                vs.into_iter().map(V::L).collect()
            }
            Carrier::Named { name, .. } if p.types.iter().any(|t| matches!(t, TypeDef::Struct(st) if &st.name.name == name)) => {
                let sd = p
                    .types
                    .iter()
                    .find_map(|t| match t {
                        TypeDef::Struct(st) if &st.name.name == name => Some(st),
                        _ => None,
                    })
                    .expect("a struct carrier");
                let mut vs = vec![BTreeMap::new()];
                for fd in &sd.fields {
                    let mut next = Vec::new();
                    for m in &vs {
                        for n in self.ints.clone() {
                            let mut m2: BTreeMap<String, V> = m.clone();
                            m2.insert(format!("f_{}", fd.name), V::I(n.into()));
                            next.push(m2);
                        }
                    }
                    vs = next;
                }
                vs.into_iter().map(V::S).collect()
            }
            Carrier::Named { name, .. } => {
                let e = p
                    .types
                    .iter()
                    .find_map(|t| match t {
                        TypeDef::Enum(e) if &e.name.name == name => Some(e),
                        _ => None,
                    })
                    .expect("an enum carrier");
                let mut vs = Vec::new();
                for k in 0..e.variants.len() as u32 {
                    let n = e.payload(k).len() as u32;
                    for bits in 0..(1u32 << n) {
                        vs.push(V::E(k, (0..n).map(|i| V::I(((bits >> i) & 1).into())).collect()));
                    }
                }
                vs
            }
            other => panic!("no small domain for {other:?}"),
        }
    }
}

/// The binder identities a term mentions (bound ones included; callers intersect).
fn var_ids(t: &Term) -> BTreeSet<Bid> {
    let text = format!("{t:?}");
    text.match_indices("Var(").filter_map(|(k, _)| text[k + 4..].split(')').next()?.parse().ok()).collect()
}

fn i(n: i64) -> V {
    V::I(n.into())
}

fn b(v: bool) -> V {
    V::B(v)
}

#[test]
fn biguint_subtraction_requires_nonnegative_difference_before_assuming_its_range() {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "cost", Ty::BigUint);
    let x = f.param("x", Ty::BigUint, ParamMode::Value);
    let result = f.temp(Ty::BigUint);
    let threshold = (BigInt::from(1) << 256usize) + 7;
    let sub = bin(BinOp::Sub, copy(x), Operand::Const(ConstVal::big_int(&threshold, true)));
    pb.add_fn(f.finish(vec![let_(result, sub), ret(copy(result))]));
    let p = pb.finish();
    assert!(crate::enumerate(&p).is_err());
    let obs = crate::enumerate_with(&p, Rules::V2).unwrap();
    let o = goal(&obs, Class::Overflow, 0);
    let cx = Cx::new(&p);
    let check = |x| cx.check(&o.goal, &[("x0_x", V::I(x))]);
    // No machine upper bound, and at this site no hypothesis about the result.
    assert_eq!(check(&threshold << 1usize), (true, true));
    assert_eq!(check(threshold.clone()), (true, true));
    assert_eq!(check(&threshold - 1), (true, false));
    assert_eq!(check(BigInt::from(-1)), (false, false));
    let bundle = statements(&p, &obs);
    assert!(bundle.goal(&o.id).unwrap().statement.contains(&threshold.to_string()));
}

#[test]
fn bigint_coercion_to_biguint_checks_even_beyond_machine_limits() {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "convert", Ty::BigUint);
    let x = f.param("x", Ty::BigInt, ParamMode::Value);
    let result = f.temp(Ty::BigUint);
    pb.add_fn(f.finish(vec![let_(result, Rvalue::Coerce(copy(x))), ret(copy(result))]));
    let p = pb.finish();
    let obs = crate::enumerate_with(&p, Rules::V2).unwrap();
    let g = &goal(&obs, Class::Overflow, 0).goal;
    let cx = Cx::new(&p);
    let check = |x| cx.check(g, &[("x0_x", V::I(x))]);
    let large = BigInt::from(1) << 512usize;
    assert_eq!(check(large.clone()), (true, true));
    assert_eq!(check(-large), (true, false));
    assert_eq!(check(BigInt::from(0)), (true, true));
}

// -------------------------------------------------------------------------------------------
// §9.7 `Break`, `Continue` and the loop exit join

/// `fn f(b: bool, c: bool) -> u32 ensures <post>`:
/// `x = 0; while true invariant x == 0 { if b { x = 1; break } if c { x = 2; break } break }
/// return x`.
fn breaks(post: impl FnOnce(Spec) -> Spec) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "f", u32t());
    let bp = f.param("b", Ty::Bool, ParamMode::Value);
    let cp = f.param("c", Ty::Bool, ParamMode::Value);
    let x = f.local_mut("x", u32t());
    let r = f.result();
    f.ensures(post(r));
    let inv = s_eq(f.var(x), s_mint(0, U32));
    let body = vec![
        let_(x, use_(cint(0, U32))),
        while_(
            vec![],
            cbool(true),
            vec![inv],
            vec![],
            vec![
                if_(copy(bp), vec![assign(pl(x), cint(1, U32)), st(StmtKind::Break { depth: 0 })], vec![]),
                if_(copy(cp), vec![assign(pl(x), cint(2, U32)), st(StmtKind::Break { depth: 0 })], vec![]),
                st(StmtKind::Break { depth: 0 }),
            ],
        ),
        ret(copy(x)),
    ];
    pb.add_fn(f.finish(body));
    pb.finish()
}

#[test]
fn break_edges_join_at_the_loop_exit() {
    let p = breaks(|r| s_le(r, s_mint(2, U32)));
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    let bundle = statements(&p, &obs);
    let text = &bundle.goal(&post.id).unwrap().statement;
    // The selector of the exit edge is a binder; the false edge's `cond = false` is guarded.
    assert!(text.contains("(ex1 : Int)"), "{text}");
    assert!(text.contains("(ex1 = (0 : Int)) → (true = false)"), "{text}");
    assert!(text.contains("(h5 : (ex1 = (0 : Int)) ∨ ((ex1 = (1 : Int)) ∨ ((ex1 = (2 : Int)) ∨ (ex1 = (3 : Int)))))"), "{text}");
    // The second and third edges know that the first did not break, under their guards only.
    assert!(text.contains("(ex1 = (2 : Int)) → (x0_b = false)"), "{text}");
    assert!(text.contains("(ex1 = (3 : Int)) → (x4_x = x1_x)"), "{text}");
    let cx = Cx::new(&p);
    // Supported: valid over the small domain.
    assert_eq!(cx.counterexample(&p, &post.goal), None, "{text}");
    // Every execution satisfies the hypotheses with its own edge selected (no edge's facts
    // are imposed on another: under the branch tests alone, the third assignment would
    // contradict `b = false` of the second edge).
    let runs: [(bool, bool, i64, i64); 3] = [(true, true, 1, 1), (false, true, 2, 2), (false, false, 3, 0)];
    for (bv, cv, edge, result) in runs {
        let a = [
            ("x0_b", b(bv)),
            ("x0_c", b(cv)),
            ("x0_x", i(0)),
            ("x1_x", i(0)),
            ("x2_x", i(1)),
            ("x3_x", i(2)),
            ("ex1", i(edge)),
            ("x4_x", i(result)),
        ];
        let (hyps, claim) = cx.check(&post.goal, &a);
        assert!(hyps, "execution b={bv} c={cv} violates a hypothesis:\n{text}");
        assert!(claim);
    }
    // False: `result == 1` fails on the second edge, and the counterexample is an execution.
    let p = breaks(|r| s_eq(r, s_mint(1, U32)));
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    let cx = Cx::new(&p);
    let cex = cx.counterexample(&p, &post.goal).expect("a counterexample");
    assert!(cex.iter().any(|(n, v)| n == "ex1" && *v != i(1)), "{cex:?}");
}

/// `fn g(n: u32) [partial]`: `i = 0; while i < n invariant i <= n decreases n - i
/// { i = i + 1; if i == 3 { continue } }`.
fn counting(partial: bool, measure: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut f = FnBuilder::new("main", "g", Ty::Unit);
    let n = f.param("n", u32t(), ParamMode::Value);
    let iv = f.local_mut("i", u32t());
    let t = f.local("t", Ty::Bool);
    let u = f.local("u", u32t());
    let e = f.local("e", Ty::Bool);
    let inv = s_le(f.var(iv), f.var(n));
    let dec = if measure { vec![s_sub(s_lift(f.var(n)), s_lift(f.var(iv)))] } else { vec![] };
    let body = vec![
        let_(iv, use_(cint(0, U32))),
        while_(
            vec![let_(t, bin(BinOp::Lt, copy(iv), copy(n)))],
            copy(t),
            vec![inv],
            dec,
            vec![
                let_(u, bin(BinOp::Add, copy(iv), cint(1, U32))),
                assign(pl(iv), copy(u)),
                let_(e, bin(BinOp::Eq, copy(iv), cint(3, U32))),
                if_(copy(e), vec![st(StmtKind::Continue { depth: 0 })], vec![]),
            ],
        ),
        ret_unit(),
    ];
    let mut func = f.finish(body);
    func.partial = partial;
    pb.add_fn(func);
    pb.finish()
}

#[test]
fn continue_raises_the_back_edge_goals_at_its_site() {
    let p = counting(false, true);
    let obs = ok(&p);
    let cont_site = Site(7);
    let at: Vec<Class> = obs.list.iter().filter(|o| o.site == Some(cont_site)).map(|o| o.class).collect();
    assert_eq!(at, [Class::InvariantPreserved, Class::Termination], "{:?}", ids(&obs));
    // The back edge keeps its own goals, at the loop's site.
    let at_loop: Vec<Class> = obs.list.iter().filter(|o| o.site == Some(Site(1))).map(|o| o.class).collect();
    assert_eq!(at_loop, [Class::InvariantEntry, Class::InvariantPreserved, Class::Termination], "{:?}", ids(&obs));
    let cx = Cx::new(&p);
    for o in &obs.list {
        assert_eq!(cx.counterexample(&p, &o.goal), None, "{} is not valid", o.id);
    }
    // Partial (§9.10): no `termination` goal anywhere, every other goal unchanged.
    let q = ok(&counting(true, false));
    let classes: Vec<Class> = q.list.iter().map(|o| o.class).collect();
    assert!(!classes.contains(&Class::Termination), "{:?}", ids(&q));
    let total: Vec<(String, Class)> = obs.list.iter().filter(|o| o.class != Class::Termination).map(|o| (o.id.clone(), o.class)).collect();
    let partial: Vec<(String, Class)> = q.list.iter().map(|o| (o.id.clone(), o.class)).collect();
    assert_eq!(total, partial);
}

#[test]
fn loop_cut_intersects_fallthrough_and_continues_at_their_target_depth() {
    let x = LocalId(0);
    let y = LocalId(1);
    let live = |body: Block| initialization::pre_head(&[], &body).keeps(x);
    let nested = |body| while_(vec![], cbool(true), vec![], vec![], body);
    // These test the structural transfer alone, before validation of the
    // particular operands. The branch value must not prune either path.
    let branch = |jump| if_(cbool(false), vec![drop_(pl(x)), jump], vec![]);
    assert!(!live(vec![branch(continue_(0))]));
    assert!(live(vec![branch(break_(0))]));
    assert!(!live(vec![nested(vec![branch(continue_(1))])]));
    assert!(live(vec![nested(vec![branch(break_(1))])]));
    // An inner break reaches the normal continuation of the outer body.
    assert!(!live(vec![nested(vec![branch(break_(0))])]));
    assert!(live(vec![nested(vec![branch(break_(0))]), assign(pl(x), mov(y))]));
    // A nonlocal continue can also follow an earlier inner round that
    // consumed the root. The first round alone would keep it live.
    let inner = vec![if_(cbool(true), vec![continue_(1)], vec![drop_(pl(x)), continue_(0)])];
    assert!(!live(vec![nested(inner), ret_unit()]));
    assert!(!live(vec![switch(mov(x), vec![(Pattern::Wildcard, vec![continue_(0)])])]));
    assert!(live(vec![switch(copy(x), vec![(Pattern::Wildcard, vec![])])]));
}

#[test]
fn moved_switch_scrutinee_never_reaches_an_arm_or_the_join_as_current() {
    // Exercise the generator directly on malformed Core. The first switch
    // must still have its saved scrutinee for the tag and payload equations.
    for in_arm in [false, true] {
        let p = shapes(
            |_, s, _| {
                let second = switch(mov(s), vec![(Pattern::Wildcard, vec![])]);
                let arm = if in_arm { vec![second.clone()] } else { vec![] };
                let mut body = vec![switch(mov(s), vec![(Pattern::Wildcard, arm)])];
                if !in_arm {
                    body.push(second);
                }
                body.push(ret_unit());
                body
            },
            Ty::Unit,
        );
        let error = v2(&p).unwrap_err();
        assert!(error.message.contains("not initialized"), "{error:?}");
    }
}

#[test]
fn malformed_loop_exits_are_refused() {
    // `Break` outside any loop.
    let mut pb = ProgramBuilder::new("t");
    let f = FnBuilder::new("main", "h", Ty::Unit);
    pb.add_fn(f.finish(vec![st(StmtKind::Break { depth: 0 })]));
    assert!(v2(&pb.finish()).unwrap_err().message.contains("names no enclosing loop"));
    // `Continue` naming a loop from its own head.
    let mut pb = ProgramBuilder::new("t");
    let f = FnBuilder::new("main", "h", Ty::Unit);
    pb.add_fn(f.finish(vec![
        while_(vec![st(StmtKind::Continue { depth: 0 })], cbool(false), vec![], vec![], vec![]),
        ret_unit(),
    ]));
    assert!(v2(&pb.finish()).unwrap_err().message.contains("head of the loop"));
    // A total function calling a partial one.
    let mut pb = ProgramBuilder::new("t");
    let mut callee = FnBuilder::new("main", "spin", Ty::Unit).finish(vec![ret_unit()]);
    callee.partial = true;
    let id = pb.add_fn(callee);
    let f = FnBuilder::new("main", "h", Ty::Unit);
    pb.add_fn(f.finish(vec![call(None, id, vec![]), ret_unit()]));
    assert!(v2(&pb.finish()).unwrap_err().message.contains("partial function"));
}

// -------------------------------------------------------------------------------------------
// §9.3 tags, variant checks and binding patterns; A1 §11 payload enums

/// `enum Shape { Circle(u32), Square(u32, u32) }` and one function built by `body`.
fn shapes(build: impl FnOnce(&mut FnBuilder, LocalId, TypeId) -> Block, ret: Ty) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let id = pb.add_enum("main", "Shape", &["Circle", "Square"]);
    let mut f = FnBuilder::new("main", "area", ret);
    let s = f.param("s", Ty::Enum(id), ParamMode::Value);
    let body = build(&mut f, s, id);
    pb.add_fn(f.finish(body));
    let mut p = pb.finish();
    if let TypeDef::Enum(e) = &mut p.types[id.index()] {
        e.payloads = vec![vec![u32t()], vec![u32t(), u32t()]];
    }
    p
}

fn circle_radius(guarded: bool) -> Program {
    shapes(
        |f, s, _| {
            let t = f.local("t", u32t());
            let z = f.local("z", Ty::Bool);
            let r = f.local("r", u32t());
            let read = vec![
                st(StmtKind::VariantCheck { place: pl(s), variant: 0 }),
                let_(r, Rvalue::Load(Place { local: s, proj: vec![Proj::Variant(0), Proj::Field(0)] })),
                ret(copy(r)),
            ];
            let mut body = vec![let_(t, Rvalue::Tag(pl(s)))];
            if guarded {
                body.push(let_(z, bin(BinOp::Eq, copy(t), cint(0, U32))));
                body.push(if_(copy(z), read, vec![ret(cint(0, U32))]));
            } else {
                body.extend(read);
            }
            body
        },
        u32t(),
    )
}

#[test]
fn variant_checks_and_payload_reads() {
    // Supported: the check follows a test of the tag.
    let p = circle_radius(true);
    let obs = ok(&p);
    let g = goal(&obs, Class::Variant, 0);
    let bundle = statements(&p, &obs);
    let text = &bundle.goal(&g.id).unwrap().statement;
    assert!(text.ends_with("(MakotoPkg.m_main.tag_Shape x0_s) = (0 : Int)"), "{text}");
    assert!(text.contains("x0_t = (MakotoPkg.m_main.tag_Shape x0_s)"), "{text}");
    assert!(text.contains("((0 : Int) ≤ x0_t) ∧ (x0_t < (2 : Int))"), "{text}");
    let cx = Cx::new(&p);
    assert_eq!(cx.counterexample(&p, &g.goal), None, "{text}");
    // The payload read is the projector, and its `wf` follows from the scrutinee's.
    let post = obs.list.iter().find(|o| o.class == Class::Overflow || o.class == Class::Refinement);
    assert!(post.is_none());
    assert!(bundle.defs.contains("inductive m_main.T_Shape where\n  | v_Circle (p0 : Int)\n  | v_Square (p0 : Int) (p1 : Int)\nderiving DecidableEq\n"), "{}", bundle.defs);
    assert!(bundle.defs.contains("def m_main.tag_Shape : MakotoPkg.m_main.T_Shape → Int\n  | .v_Circle _ => (0 : Int)\n  | .v_Square _ _ => (1 : Int)\n"), "{}", bundle.defs);
    assert!(bundle.defs.contains("def m_main.field_Shape_1_1 : MakotoPkg.m_main.T_Shape → Int\n  | .v_Square _ p1 => p1\n  | _ => (0 : Int)\n"), "{}", bundle.defs);
    // False: without the test, a square refutes the check.
    let p = circle_radius(false);
    let obs = ok(&p);
    let g = goal(&obs, Class::Variant, 0);
    let cex = Cx::new(&p).counterexample(&p, &g.goal).expect("a counterexample");
    assert!(cex.iter().any(|(n, v)| n == "x0_s" && matches!(v, V::E(1, _))), "{cex:?}");
    // Malformed: a variant check of an integer, and a variant projection without a field.
    let p = shapes(
        |f, _, _| {
            let k = f.local("k", u32t());
            vec![let_(k, use_(cint(0, U32))), st(StmtKind::VariantCheck { place: pl(k), variant: 0 }), ret_unit()]
        },
        Ty::Unit,
    );
    assert!(v2(&p).is_err());
    let p = shapes(
        |f, s, id| {
            let k = f.local("k", Ty::Enum(id));
            vec![let_(k, Rvalue::Load(Place { local: s, proj: vec![Proj::Variant(0)] })), ret_unit()]
        },
        Ty::Unit,
    );
    assert!(v2(&p).unwrap_err().message.contains("not followed by a payload field"));
}

/// `match s { Circle(r) => A, Square(a, _) => B }` with `ensures result == tag(s)`.
fn tag_by_binding(swap: bool) -> Program {
    shapes(
        |f, s, id| {
            let r = f.local("r", u32t());
            let a = f.local("a", u32t());
            let res = f.result();
            let tag = Spec::new(SpecKind::Tag(Box::new(f.var(s))), Ty::MathInt, Span::DUMMY);
            f.ensures(s_eq(s_lift(res), tag));
            let _ = id;
            let (x, y) = if swap { (1, 0) } else { (0, 1) };
            vec![switch(
                mov(s),
                vec![
                    (Pattern::Bind { variant: 0, binds: vec![Some(r)] }, vec![ret(cint(x, U32))]),
                    (Pattern::Bind { variant: 1, binds: vec![Some(a), None] }, vec![ret(cint(y, U32))]),
                ],
            )]
        },
        u32t(),
    )
}

#[test]
fn binding_patterns_bind_the_projectors() {
    let p = tag_by_binding(false);
    let obs = ok(&p);
    let bundle = statements(&p, &obs);
    let cx = Cx::new(&p);
    for o in &obs.list {
        let text = &bundle.goal(&o.id).unwrap().statement;
        assert_eq!(cx.counterexample(&p, &o.goal), None, "{text}");
    }
    let first = &bundle.goal(&goal(&obs, Class::Postcondition, 0).id).unwrap().statement;
    assert!(first.contains("(MakotoPkg.m_main.tag_Shape x0_s) = (0 : Int)"), "{first}");
    assert!(first.contains("x0_r = (MakotoPkg.m_main.field_Shape_0_0 x0_s)"), "{first}");
    let second = &bundle.goal(&goal(&obs, Class::Postcondition, 1).id).unwrap().statement;
    assert!(second.contains("x0_a = (MakotoPkg.m_main.field_Shape_1_0 x0_s)"), "{second}");
    // False: the arms swapped.
    let p = tag_by_binding(true);
    let obs = ok(&p);
    let cx = Cx::new(&p);
    assert!(obs.list.iter().filter(|o| o.class == Class::Postcondition).all(|o| cx.counterexample(&p, &o.goal).is_some()));
}

#[test]
fn recursive_types_are_refused() {
    let mut pb = ProgramBuilder::new("t");
    let id = pb.add_enum("main", "List", &["Nil", "Cons"]);
    let mut f = FnBuilder::new("main", "len", Ty::Unit);
    f.param("l", Ty::Enum(id), ParamMode::Value);
    pb.add_fn(f.finish(vec![ret_unit()]));
    let mut p = pb.finish();
    if let TypeDef::Enum(e) = &mut p.types[id.index()] {
        e.payloads = vec![vec![], vec![u32t(), Ty::Box(Box::new(Ty::Enum(id)))]];
    }
    assert!(v2(&p).unwrap_err().message.contains("a recursive type"));
}

// -------------------------------------------------------------------------------------------
// §9.12: the `U0006` lift

fn host_read(p: &mut ProgramBuilder) -> (FnId, Func) {
    let f = intrinsic_func(Intrinsic::Host(HostOp::Read));
    let id = p.add_fn(f.clone());
    (id, f)
}

/// The canonical `os_read(h, out, start, n)` contract (ch. 03 §6.2, ch. 04 §9.12): H2 and
/// the window `[start, start + n)`. `a_override` replaces `a` in the window's `A` part.
fn read_contract(f: &mut Func, a_override: Option<Spec>) {
    let local = |f: &Func, k: usize| {
        let d = &f.locals[k];
        Spec::new(SpecKind::Local(LocalId(k as u32)), d.ty.clone(), Span::DUMMY)
    };
    let bytes = || Ty::Seq(Box::new(Ty::Int(IntTy::U8)));
    let view = |e: Spec| Spec::new(SpecKind::View(Box::new(e)), bytes(), Span::DUMMY);
    let len = |e: Spec| Spec::new(SpecKind::SeqLen(Box::new(e)), Ty::MathInt, Span::DUMMY);
    let sub = |e: Spec, lo: Spec, hi: Spec| Spec::new(SpecKind::SeqSubrange(Box::new(e), Box::new(lo), Box::new(hi)), bytes(), Span::DUMMY);
    let out = || view(local(f, 1));
    let old_out = || view(s_old(local(f, 1)));
    let a = || s_lift(local(f, 2));
    let bnd = || s_add(s_lift(local(f, 2)), s_lift(local(f, 3)));
    let result = || s_lift(s_result(Ty::Int(IntTy::I64)));
    let range = s_or(
        s_and(s_le(s_int(-4095), result()), s_le(result(), s_int(-1))),
        s_and(s_le(s_int(0), result()), s_le(result(), s_lift(local(f, 3)))),
    );
    let guard = s_and(s_and(s_le(s_int(0), a()), s_le(a(), bnd())), s_le(bnd(), len(old_out())));
    let a_in = a_override.unwrap_or_else(a);
    let then = s_and(
        s_and(s_eq(len(out()), len(old_out())), s_eq(sub(out(), s_int(0), a_in.clone()), sub(old_out(), s_int(0), a_in))),
        s_eq(sub(out(), bnd(), len(out())), sub(old_out(), bnd(), len(old_out()))),
    );
    let otherwise = s_and(s_eq(out(), old_out()), s_lt(result(), s_int(0)));
    let window = Spec::new(SpecKind::If(Box::new(guard), Box::new(then), Box::new(otherwise)), Ty::Bool, Span::DUMMY);
    for prop in [range, window] {
        f.ensures.push(Clause { prop, origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
    }
}

/// `fn rd(h: i64, buf: &mut [u8]) -> i64 ensures result <= 4 { return os_read(h, buf, 0, 4) }`
fn reader(contract: impl FnOnce(&mut Func)) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let (id, mut rec) = host_read(&mut pb);
    contract(&mut rec);
    let mut p0 = pb;
    let mut f = FnBuilder::new("main", "rd", Ty::Int(IntTy::I64));
    let h = f.param("h", Ty::Int(IntTy::I64), ParamMode::Value);
    let buf = f.param("buf", Ty::Slice(Box::new(Ty::Int(IntTy::U8))), ParamMode::RefMut);
    let r = f.local("r", Ty::Int(IntTy::I64));
    let res = f.result();
    f.ensures(s_le(s_lift(res), s_int(4)));
    let body = vec![
        call(Some(r), id, vec![Arg::Value(copy(h)), Arg::Mut(pl(buf)), Arg::Value(cint(0, IntTy::Usize)), Arg::Value(cint(4, IntTy::Usize))]),
        ret(copy(r)),
    ];
    p0.add_fn(f.finish(body));
    let mut p = p0.finish();
    p.fns[id.index()] = rec;
    p
}

#[test]
fn host_contracts_lift_u0006() {
    // Rules version 1 keeps `U0006`; rules version 2 needs the contract (`U0007`).
    let p = reader(|_| {});
    let e = crate::enumerate::admit(&p, Rules::V1).unwrap_err();
    assert_eq!(e[0].code, names::U_CHECKED_ONLY);
    let e = crate::enumerate::admit(&p, Rules::V2).unwrap_err();
    assert_eq!(e[0].code, names::U_NO_CONTRACT);
    assert!(e[0].notes.iter().any(|n| n.contains("main::rd")), "{e:#?}");
    // H1: a precondition is refused (`U0008`).
    let p = reader(|f| {
        read_contract(f, None);
        f.requires.push(Clause { prop: s_bool(true), origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
    });
    assert_eq!(crate::enumerate::admit(&p, Rules::V2).unwrap_err()[0].code, names::U_HOST_CONTRACT_SHAPE);
    // H3: a window whose ends differ between its guard and its body is refused.
    let p = reader(|f| {
        let other = s_int(1);
        read_contract(f, Some(other));
    });
    assert_eq!(crate::enumerate::admit(&p, Rules::V2).unwrap_err()[0].code, names::U_HOST_CONTRACT_SHAPE);
    // A free-form clause is refused (H5).
    let p = reader(|f| {
        read_contract(f, None);
        f.ensures.push(Clause { prop: s_bool(true), origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
    });
    assert_eq!(crate::enumerate::admit(&p, Rules::V2).unwrap_err()[0].code, names::U_HOST_CONTRACT_SHAPE);
    // Supported: the canonical contract, encoded as a splice over a fresh `w<s>`.
    let p = reader(|f| read_contract(f, None));
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    let bundle = statements(&p, &obs);
    let text = &bundle.goal(&post.id).unwrap().statement;
    assert!(text.contains("(w0 : List Int)"), "{text}");
    assert!(text.contains("x1_buf = (Makoto.V2.list_splice x0_buf (0 : Int) ((0 : Int) + (4 : Int)) w0)") || text.contains("Makoto.V2.list_splice"), "{text}");
    assert!(text.contains("(Makoto.Seq.len w0) = (((0 : Int) + (4 : Int)) - (0 : Int))"), "{text}");
    assert!(text.contains("∧ (cr0 < (0 : Int))"), "{text}");
    // No goal is raised at the host call (H1).
    assert!(obs.list.iter().all(|o| o.site != Some(Site(0))), "{:?}", ids(&obs));
    // The clock records promise any `i64`: their declaration is `ensures true` (H2). A record
    // without a clause has no declaration (U0007).
    let clock = |op: HostOp, clause: Option<Spec>| {
        let mut pb = ProgramBuilder::new("t");
        let mut rec = intrinsic_func(Intrinsic::Host(op));
        if let Some(prop) = clause {
            rec.ensures.push(Clause { prop, origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
        }
        let id = pb.add_fn(rec);
        let mut f = FnBuilder::new("main", "now", Ty::Int(IntTy::I64));
        let t = f.local("t", Ty::Int(IntTy::I64));
        pb.add_fn(f.finish(vec![call(Some(t), id, vec![]), ret(copy(t))]));
        pb.finish()
    };
    let p = clock(HostOp::UnixSeconds, None);
    assert_eq!(crate::enumerate::admit(&p, Rules::V1).unwrap_err()[0].code, names::U_CHECKED_ONLY);
    assert_eq!(crate::enumerate::admit(&p, Rules::V2).unwrap_err()[0].code, names::U_NO_CONTRACT);
    ok(&clock(HostOp::UnixSeconds, Some(s_bool(true))));
    ok(&clock(HostOp::UnixMs, Some(s_bool(true))));
    // Only those two rows promise nothing: the steady clock has a result range.
    let e = crate::enumerate::admit(&clock(HostOp::SteadyMs, Some(s_bool(true))), Rules::V2).unwrap_err();
    assert_eq!(e[0].code, names::U_HOST_CONTRACT_SHAPE);
}

/// `fn clear(b: &mut [u8]) -> i64 ensures result == 0 { let r = os_wipe(b); return r }`, with
/// the record's clauses: none (a 0.1 record), its 0.1 contract, or a changed one.
fn wiping(contract: Option<bool>) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut rec = intrinsic_func(Intrinsic::Host(HostOp::Wipe));
    if let Some(exact) = contract {
        let bytes = Ty::Seq(Box::new(Ty::Int(IntTy::U8)));
        let out = || Spec::new(SpecKind::View(Box::new(Spec::new(SpecKind::Local(LocalId(0)), rec.locals[0].ty.clone(), Span::DUMMY))), bytes.clone(), Span::DUMMY);
        let status = s_eq(s_lift(s_result(Ty::Int(IntTy::I64))), s_int(if exact { 0 } else { 1 }));
        let k = BoundId(0);
        let len = Spec::new(SpecKind::SeqLen(Box::new(out())), Ty::MathInt, Span::DUMMY);
        let binder = Binder { id: k, name: "k".into(), ty: Ty::MathInt, range: Some(Box::new((s_int(0), len))) };
        let at = Spec::new(SpecKind::SeqIndex(Box::new(out()), Box::new(Spec::new(SpecKind::Bound(k), Ty::MathInt, Span::DUMMY))), Ty::Int(IntTy::U8), Span::DUMMY);
        let cleared = Spec::new(SpecKind::Forall(vec![binder], Box::new(s_eq(s_lift(at), s_int(0)))), Ty::Bool, Span::DUMMY);
        for prop in [status, cleared] {
            rec.ensures.push(Clause { prop, origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
        }
    }
    let id = pb.add_fn(rec);
    let mut f = FnBuilder::new("main", "clear", Ty::Int(IntTy::I64));
    let b = f.param("b", Ty::Slice(Box::new(Ty::Int(IntTy::U8))), ParamMode::RefMut);
    let r = f.local("r", Ty::Int(IntTy::I64));
    let res = f.result();
    f.ensures(s_eq(s_lift(res), s_int(0)));
    pb.add_fn(f.finish(vec![call(Some(r), id, vec![Arg::Mut(pl(b))]), ret(copy(r))]));
    pb.finish()
}

#[test]
fn the_wipe_record_keeps_its_built_in_contract() {
    // H6: no clause, or exactly the 0.1 contract; the built-in encoding states it once.
    let shape = |p: &Program| {
        let obs = ok(p);
        let bundle = statements(p, &obs);
        obs.list.iter().map(|o| (o.class, o.site, bundle.goal(&o.id).unwrap().statement.matches("wipe_index").count())).collect::<Vec<_>>()
    };
    let bare = shape(&wiping(None));
    assert!(bare.iter().any(|(c, _, n)| *c == Class::Postcondition && *n > 0), "{bare:?}");
    assert_eq!(shape(&wiping(Some(true))), bare);
    let e = crate::enumerate::admit(&wiping(Some(false)), Rules::V2).unwrap_err();
    assert_eq!(e[0].code, names::U_HOST_CONTRACT_SHAPE);
    assert!(e[0].message.contains("H6"), "{e:?}");
}

// -------------------------------------------------------------------------------------------
// §9.3 range checks, projected loans, disjointness and splice write-back

fn words() -> Ty {
    Ty::Slice(Box::new(u32t()))
}

fn len_kept(f: &FnBuilder, a: LocalId) -> Spec {
    let seq = Ty::Seq(Box::new(u32t()));
    let view = |e: Spec| Spec::new(SpecKind::View(Box::new(e)), seq.clone(), Span::DUMMY);
    let len = |e: Spec| Spec::new(SpecKind::SeqLen(Box::new(e)), Ty::MathInt, Span::DUMMY);
    s_eq(len(view(f.var(a))), len(view(s_old(f.var(a)))))
}

/// `fn f(a: &mut [u32], lo: usize, hi: usize) ensures len(a) == len(old(a))`:
/// `range_check a[lo..hi]; touch(&mut a[lo..hi])`, `touch(s: &mut [u32])` without a contract.
fn range_loan(guarded: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut touch = FnBuilder::new("main", "touch", Ty::Unit);
    touch.param("s", words(), ParamMode::RefMut);
    let touch = pb.add_fn(touch.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "f", Ty::Unit);
    let a = f.param("a", words(), ParamMode::RefMut);
    let lo = f.param("lo", Ty::Int(IntTy::Usize), ParamMode::Value);
    let hi = f.param("hi", Ty::Int(IntTy::Usize), ParamMode::Value);
    let l = f.local("l", Ty::Int(IntTy::Usize));
    let h = f.local("h", Ty::Int(IntTy::Usize));
    if guarded {
        let seq = Ty::Seq(Box::new(u32t()));
        let len = Spec::new(SpecKind::SeqLen(Box::new(Spec::new(SpecKind::View(Box::new(f.var(a))), seq, Span::DUMMY))), Ty::MathInt, Span::DUMMY);
        let pre = s_and(s_le(s_lift(f.var(lo)), s_lift(f.var(hi))), s_le(s_lift(f.var(hi)), len));
        f.requires(pre);
    }
    let post = len_kept(&f, a);
    f.ensures(post);
    let body = vec![
        st(StmtKind::RangeCheck { place: pl(a), lo: copy(lo), hi: copy(hi), lo_dst: l, hi_dst: h }),
        call(None, touch, vec![Arg::Mut(Place { local: a, proj: vec![Proj::Range(l, h)] })]),
        ret_unit(),
    ];
    pb.add_fn(f.finish(body));
    pb.finish()
}

#[test]
fn range_checks_and_range_loans() {
    let p = range_loan(true);
    let obs = ok(&p);
    let f: Vec<&Obligation> = obs.list.iter().filter(|o| o.item == "main::f").collect();
    let classes: Vec<Class> = f.iter().map(|o| o.class).collect();
    assert_eq!(classes, [Class::Bounds, Class::Bounds, Class::Postcondition], "{:?}", ids(&obs));
    let bundle = statements(&p, &obs);
    let cx = Cx::narrow(&p);
    for o in &f {
        let text = &bundle.goal(&o.id).unwrap().statement;
        assert_eq!(cx.counterexample(&p, &o.goal), None, "{text}");
    }
    let post = &bundle.goal(&f[2].id).unwrap().statement;
    assert!(post.contains("x1_a = (Makoto.V2.list_splice x0_a x0_l x0_h cw1_0)"), "{post}");
    assert!(post.contains("(Makoto.Seq.len cw1_0) = (Makoto.Seq.len (Makoto.V2.list_slice x0_a x0_l x0_h))"), "{post}");
    assert!(post.contains("(Makoto.Seq.len cw1_0) = (x0_h - x0_l)"), "{post}");
    let lo_hi = &bundle.goal(&f[0].id).unwrap().statement;
    assert!(lo_hi.ends_with("x0_lo ≤ x0_hi"), "{lo_hi}");
    // False: without the precondition both range goals have counterexamples.
    let p = range_loan(false);
    let obs = ok(&p);
    let cx = Cx::narrow(&p);
    for o in obs.list.iter().filter(|o| o.class == Class::Bounds) {
        assert!(cx.counterexample(&p, &o.goal).is_some(), "{} should be refutable", o.id);
    }
}

/// `fn g(a: &mut [u32], i: usize, j: usize) [requires i != j]`:
/// `ci = check(i); cj = check(j); pair(&mut a[ci], &mut a[cj])`.
fn two_elements(distinct: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut pair = FnBuilder::new("main", "pair", Ty::Unit);
    pair.param("x", u32t(), ParamMode::RefMut);
    pair.param("y", u32t(), ParamMode::RefMut);
    let pair = pb.add_fn(pair.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "g", Ty::Unit);
    let a = f.param("a", words(), ParamMode::RefMut);
    let iv = f.param("i", Ty::Int(IntTy::Usize), ParamMode::Value);
    let jv = f.param("j", Ty::Int(IntTy::Usize), ParamMode::Value);
    let ci = f.local("ci", Ty::Int(IntTy::Usize));
    let cj = f.local("cj", Ty::Int(IntTy::Usize));
    if distinct {
        let pre = s_ne(f.var(iv), f.var(jv));
        f.requires(pre);
    }
    let post = len_kept(&f, a);
    f.ensures(post);
    let body = vec![
        bounds_check(ci, copy(iv), pl(a)),
        bounds_check(cj, copy(jv), pl(a)),
        call(None, pair, vec![Arg::Mut(pl_index(pl(a), ci)), Arg::Mut(pl_index(pl(a), cj))]),
        ret_unit(),
    ];
    pb.add_fn(f.finish(body));
    pb.finish()
}

#[test]
fn element_loans_are_disjoint_and_written_back_by_list_set() {
    let p = two_elements(true);
    let obs = ok(&p);
    let d = goal(&obs, Class::Disjoint, 0);
    assert_eq!(d.site, Some(Site(2)));
    let bundle = statements(&p, &obs);
    let text = &bundle.goal(&d.id).unwrap().statement;
    assert!(text.ends_with("x0_ci ≠ x0_cj"), "{text}");
    let cx = Cx::narrow(&p);
    // (The bounds goals of the two checks need a length precondition; they are not the
    // subject here.)
    for o in obs.list.iter().filter(|o| o.item == "main::g" && o.class != Class::Bounds) {
        let text = &bundle.goal(&o.id).unwrap().statement;
        assert_eq!(cx.counterexample(&p, &o.goal), None, "{text}");
    }
    let post = &bundle.goal(&goal(&obs, Class::Postcondition, 0).id).unwrap().statement;
    assert!(post.contains("x1_a = (Makoto.V2.list_set (Makoto.V2.list_set x0_a x0_ci cw2_0) x0_cj cw2_1)"), "{post}");
    // False: the same index twice is not refuted by anything.
    let p = two_elements(false);
    let obs = ok(&p);
    let d = goal(&obs, Class::Disjoint, 0);
    let cex = Cx::narrow(&p).counterexample(&p, &d.goal).expect("a counterexample");
    let get = |n: &str| cex.iter().find(|(m, _)| m == n).map(|(_, v)| v.clone());
    assert_eq!(get("x0_ci"), get("x0_cj"), "{cex:?}");
    // Malformed: the same element lent twice.
    let mut pb = ProgramBuilder::new("t");
    let mut pair = FnBuilder::new("main", "pair", Ty::Unit);
    pair.param("x", u32t(), ParamMode::RefMut);
    pair.param("y", u32t(), ParamMode::Ref);
    let pair = pb.add_fn(pair.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "g", Ty::Unit);
    let a = f.param("a", words(), ParamMode::RefMut);
    let iv = f.param("i", Ty::Int(IntTy::Usize), ParamMode::Value);
    let ci = f.local("ci", Ty::Int(IntTy::Usize));
    pb.add_fn(f.finish(vec![
        bounds_check(ci, copy(iv), pl(a)),
        call(None, pair, vec![Arg::Mut(pl_index(pl(a), ci)), Arg::Shared(pl_index(pl(a), ci))]),
        ret_unit(),
    ]));
    assert!(v2(&pb.finish()).unwrap_err().message.contains("overlapping loans"));
}

// -------------------------------------------------------------------------------------------
// §9.9 tasks and locks

/// `fn h(m: &Mutex<u32>) -> u32 ensures result <= 5 { return with_lock(m, get) }` where
/// `get(c: &mut u32) -> u32 requires <pre> ensures result <= 5 && c == old(c)`.
fn locked(pre: Option<i128>) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut get = FnBuilder::new("main", "get", u32t());
    let c = get.param("c", u32t(), ParamMode::RefMut);
    if let Some(k) = pre {
        let req = s_lt(get.var(c), s_mint(k, U32));
        get.requires(req);
    }
    let r = get.result();
    let ens = s_and(s_le(r, s_mint(5, U32)), s_eq(get.var(c), s_old(get.var(c))));
    get.ensures(ens);
    let cl = get.local("t", u32t());
    let get = pb.add_fn(get.finish(vec![let_(cl, use_(cint(0, U32))), ret(copy(cl))]));
    let mut f = FnBuilder::new("main", "h", u32t());
    let m = f.param("m", Ty::Mutex(Box::new(u32t())), ParamMode::Ref);
    let out = f.local("out", u32t());
    let res = f.result();
    f.ensures(s_le(res, s_mint(5, U32)));
    pb.add_fn(f.finish(vec![st(StmtKind::WithLock { dst: Some(out), mutex: pl(m), callee: get, args: vec![] }), ret(copy(out))]));
    pb.finish()
}

#[test]
fn locked_calls_bind_fresh_cells() {
    let p = locked(None);
    let obs = ok(&p);
    let post = obs.list.iter().find(|o| o.item == "main::h" && o.class == Class::Postcondition).expect("postcondition");
    let bundle = statements(&p, &obs);
    let text = &bundle.goal(&post.id).unwrap().statement;
    assert!(text.contains("(cr0 : Int) (lk0_in : Int) (lk0_out : Int)"), "{text}");
    assert!(text.contains("lk0_out = lk0_in"), "{text}");
    assert_eq!(Cx::new(&p).counterexample(&p, &post.goal), None, "{text}");
    // False: a precondition on the content is not implied by the lock invariant alone.
    let p = locked(Some(3));
    let obs = ok(&p);
    let pre = obs.list.iter().find(|o| o.item == "main::h" && o.class == Class::Precondition).expect("precondition");
    let cex = Cx::new(&p).counterexample(&p, &pre.goal).expect("a counterexample");
    assert!(cex.iter().any(|(n, v)| n == "lk0_in" && *v == i(3)), "{cex:?}");
    // Malformed: a lock of something that is not a mutex.
    let mut pb = ProgramBuilder::new("t");
    let mut get = FnBuilder::new("main", "get", Ty::Unit);
    get.param("c", u32t(), ParamMode::RefMut);
    let get = pb.add_fn(get.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "h", Ty::Unit);
    let m = f.param("m", u32t(), ParamMode::Ref);
    pb.add_fn(f.finish(vec![st(StmtKind::WithLock { dst: None, mutex: pl(m), callee: get, args: vec![] }), ret_unit()]));
    assert!(v2(&pb.finish()).unwrap_err().message.contains("not a Mutex"));
}

/// `fn s() { t = spawn work(<arg>) }` with `work(n: u32) requires n < 3`.
fn spawning(arg: i128) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let mut work = FnBuilder::new("main", "work", Ty::Unit);
    let n = work.param("n", u32t(), ParamMode::Value);
    let req = s_lt(work.var(n), s_mint(3, U32));
    work.requires(req);
    let work = pb.add_fn(work.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "s", Ty::Unit);
    let t = f.local("t", Ty::Option(Box::new(Ty::Task(Box::new(Ty::Unit)))));
    pb.add_fn(f.finish(vec![st(StmtKind::Spawn { dst: t, callee: work, args: vec![cint(arg, U32)] }), ret_unit()]));
    pb.finish()
}

#[test]
fn spawn_raises_the_callee_preconditions() {
    for (arg, valid) in [(1, true), (5, false)] {
        let p = spawning(arg);
        let obs = ok(&p);
        let pre = obs.list.iter().find(|o| o.item == "main::s").expect("a goal of the spawner");
        assert_eq!(pre.class, Class::Precondition);
        assert_eq!(Cx::new(&p).counterexample(&p, &pre.goal).is_none(), valid, "{}", pre.id);
    }
}

// -------------------------------------------------------------------------------------------
// §9.4 refinements of aggregates

/// `struct Point { x: i32, y: i32 }` and `type Pos = Point where self.x > 0`.
fn point_types(pb: &mut ProgramBuilder) -> (TypeId, TypeId) {
    let i32t = Ty::Int(IntTy::I32);
    let point = pb.add_struct("main", "Point", &[("x", i32t.clone()), ("y", i32t.clone())], true);
    let pred = s_gt(s_lift(s_field(s_self(Ty::Struct(point)), 0, i32t)), s_int(0));
    (point, pb.add_refine("main", "Pos", Ty::Struct(point), pred))
}

/// `fn set(p: &mut Pos, v: i32) [requires v > 0] { p.x = v }`.
fn store_below(guarded: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let (_, pos) = point_types(&mut pb);
    let mut f = FnBuilder::new("main", "set", Ty::Unit);
    let pv = f.param("p", Ty::Refined(pos), ParamMode::RefMut);
    let v = f.param("v", Ty::Int(IntTy::I32), ParamMode::Value);
    if guarded {
        let pre = s_gt(s_lift(f.var(v)), s_int(0));
        f.requires(pre);
    }
    pb.add_fn(f.finish(vec![assign(pl_field(pv, &[0]), copy(v)), ret_unit()]));
    pb.finish()
}

/// `fn lend(q: &mut Pos) { setx(&mut q.x) }` with `fn setx(x: &mut i32) [ensures *x > 0]`.
fn write_back_below(guarded: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let (_, pos) = point_types(&mut pb);
    let mut g = FnBuilder::new("main", "setx", Ty::Unit);
    let x = g.param("x", Ty::Int(IntTy::I32), ParamMode::RefMut);
    if guarded {
        let post = s_gt(s_lift(g.var(x)), s_int(0));
        g.ensures(post);
    }
    let setx = pb.add_fn(g.finish(vec![assign(pl(x), cint(1, IntTy::I32)), ret_unit()]));
    let mut f = FnBuilder::new("main", "lend", Ty::Unit);
    let q = f.param("q", Ty::Refined(pos), ParamMode::RefMut);
    pb.add_fn(f.finish(vec![call(None, setx, vec![Arg::Mut(pl_field(q, &[0]))]), ret_unit()]));
    pb.finish()
}

/// `fn show(q: &Pos)` called as `show(&pt)` with `pt: &Point` [requires pt.x > 0], or with an
/// exclusive loan at `&mut Pos`.
fn loan_at_refined(guarded: bool, exclusive: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let (point, pos) = point_types(&mut pb);
    let mode = if exclusive { ParamMode::RefMut } else { ParamMode::Ref };
    let mut g = FnBuilder::new("main", "show", Ty::Unit);
    g.param("q", Ty::Refined(pos), mode);
    let show = pb.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", "caller", Ty::Unit);
    let pt = f.param("pt", Ty::Struct(point), mode);
    if guarded {
        let pre = s_gt(s_lift(s_field(f.var(pt), 0, Ty::Int(IntTy::I32))), s_int(0));
        f.requires(pre);
    }
    let arg = if exclusive { Arg::Mut(pl(pt)) } else { Arg::Shared(pl(pt)) };
    pb.add_fn(f.finish(vec![call(None, show, vec![arg]), ret_unit()]));
    pb.finish()
}

fn refinement_goal_is(p: &Program, valid: bool) -> String {
    let obs = ok(p);
    let r = goal(&obs, Class::Refinement, 0);
    let text = statements(p, &obs).goal(&r.id).unwrap().statement.clone();
    let cex = Cx::new(p).counterexample(p, &r.goal);
    assert_eq!(cex.is_none(), valid, "{text}
{cex:?}");
    text
}

#[test]
fn stores_below_a_refined_root_raise_its_predicate() {
    let p = store_below(true);
    // A refinement of an aggregate is a 0.2 construct (ch. 03 §6.1).
    assert!(crate::enumerate::admit(&p, Rules::V1).is_err());
    let obs = ok(&p);
    let r = goal(&obs, Class::Refinement, 0);
    assert_eq!(r.site, Some(Site(0)));
    assert!(r.description.contains("this store keeps `p#0` of type `main::Pos`"), "{}", r.description);
    let text = refinement_goal_is(&p, true);
    // The goal is on the updated root, before the root's `wf` is a fact.
    assert!(text.trim_end().ends_with(".f_x > (0 : Int)"), "{text}");
    assert_eq!(text.matches(".f_x > (0 : Int)").count(), 2, "{text}");
    refinement_goal_is(&store_below(false), false);
}

#[test]
fn write_backs_below_a_refined_root_raise_its_predicate() {
    let p = write_back_below(true);
    let obs = ok(&p);
    let r = goal(&obs, Class::Refinement, 0);
    assert_eq!(r.site, Some(Site(0)));
    assert!(r.description.contains("write-back"), "{}", r.description);
    refinement_goal_is(&p, true);
    refinement_goal_is(&write_back_below(false), false);
}

#[test]
fn loans_at_refined_formals_raise_the_missing_predicate() {
    let p = loan_at_refined(true, false);
    let obs = ok(&p);
    let r = goal(&obs, Class::Refinement, 0);
    assert!(r.description.contains("the loan of `pt#0` has type `main::Pos`"), "{}", r.description);
    refinement_goal_is(&p, true);
    refinement_goal_is(&loan_at_refined(false, false), false);
    // D-39: only shared loans may strengthen.
    let e = v2(&loan_at_refined(true, true)).unwrap_err();
    assert!(e.message.contains("D-39"), "{e:?}");
}

// -------------------------------------------------------------------------------------------
// §9.13 identities of instances

/// `fn <name>(a: &[u32], i: usize) { let c = a[i]; }` for each name, in order.
fn instances(names: &[&str]) -> Program {
    let mut pb = ProgramBuilder::new("t");
    for n in names {
        let mut f = FnBuilder::new("main", n, Ty::Unit);
        let a = f.param("a", Ty::Slice(Box::new(u32t())), ParamMode::Ref);
        let iv = f.param("i", Ty::Int(IntTy::Usize), ParamMode::Value);
        let c = f.local("c", Ty::Int(IntTy::Usize));
        pb.add_fn(f.finish(vec![bounds_check(c, copy(iv), pl(a)), ret_unit()]));
    }
    pb.finish()
}

#[test]
fn instances_are_identified_by_their_canonical_names() {
    let ids_of = |p: &Program| ok(p).list.iter().map(|o| o.id.clone()).collect::<Vec<_>>();
    let one = ids_of(&instances(&["sum<u32>", "{closure#0}"]));
    assert_eq!(one, ["main::sum<u32>#s0.bounds.1", "main::{closure#0}#s0.bounds.1"]);
    // Other instances and items never change an instance's identities.
    let more = ids_of(&instances(&["sum<u64>", "<main::P as main::Tr>::m", "sum<u32>", "{closure#0}"]));
    assert_eq!(more[2..], one[..]);
    assert_eq!(more[1], "main::<main::P as main::Tr>::m#s0.bounds.1");
    // Rules version 1 keeps the 0.1 identifier rule.
    let e = crate::enumerate::enumerate_validated_with(&instances(&["sum<u32>"]), Rules::V1).unwrap_err();
    assert_eq!(e.code, names::U_IDENT);
    // Not a canonical name: unbalanced, a dot, a stray space.
    for bad in ["sum<u32", "a.b", "sum <u32>", "f>"] {
        assert_eq!(v2(&instances(&[bad])).unwrap_err().code, names::U_IDENT, "{bad}");
    }
}

// -------------------------------------------------------------------------------------------
// §9.9 atomics: calls with contracts whose results are fresh `wf` symbols

/// A synchronisation record with the declaration `ensures true` (lane L12's convention).
fn sync_record(op: SyncOp, name: &str, params: &[(&str, Ty, ParamMode)], ret: Ty) -> Func {
    let mut g = FnBuilder::new("main", name, ret);
    for (n, t, m) in params {
        g.param(n, t.clone(), *m);
    }
    g.ensures_from(s_bool(true), ClauseOrigin::Intrinsic);
    let mut f = g.finish(vec![]);
    f.body = None;
    f.intrinsic = Some(Intrinsic::Sync(op));
    f
}

/// `fn twice(a: &Atomic<u32>) -> bool ensures result { let x = atomic_load(a); let y =
/// atomic_load(a); return x == y }`: false, no fact about the cell survives. With `valid`,
/// `return y <= 4294967295`: valid from the read's `wf` alone.
fn two_loads(valid: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let cell = Ty::Atomic(Box::new(u32t()));
    let load = pb.add_fn(sync_record(SyncOp::AtomicLoad, "atomic_load_u32", &[("a", cell.clone(), ParamMode::Ref)], u32t()));
    let mut f = FnBuilder::new("main", "twice", Ty::Bool);
    let a = f.param("a", cell, ParamMode::Ref);
    let x = f.local("x", u32t());
    let y = f.local("y", u32t());
    let r = f.local("r", Ty::Bool);
    let res = f.result();
    f.ensures(res);
    let body = vec![
        call(Some(x), load, vec![Arg::Shared(pl(a))]),
        call(Some(y), load, vec![Arg::Shared(pl(a))]),
        let_(r, if valid { bin(BinOp::Le, copy(y), cint(4294967295, U32)) } else { bin(BinOp::Eq, copy(x), copy(y)) }),
        ret(copy(r)),
    ];
    pb.add_fn(f.finish(body));
    pb.finish()
}

#[test]
fn atomic_reads_are_fresh_symbols() {
    let p = two_loads(true);
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    assert_eq!(Cx::new(&p).counterexample(&p, &post.goal), None);
    let p = two_loads(false);
    // An atomic record is a 0.2 construct, and a record without a declaration is refused.
    assert!(crate::enumerate::admit(&p, Rules::V1).is_err());
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    let text = statements(&p, &obs).goal(&post.id).unwrap().statement.clone();
    assert!(text.contains("(cr0 : Int)") && text.contains("(cr1 : Int)"), "{text}");
    // Each read is `wf` at `u32` and nothing else: two reads may differ.
    let cex = Cx::new(&p).counterexample(&p, &post.goal).expect("two reads may differ");
    let read = |n: &str| cex.iter().find(|(s, _)| s == n).map(|(_, v)| v.clone());
    assert_ne!(read("cr0"), read("cr1"), "{cex:?}");
    let mut bare = two_loads(false);
    bare.fns.iter_mut().find(|f| matches!(f.intrinsic, Some(Intrinsic::Sync(_)))).expect("the record").ensures.clear();
    assert_eq!(v2(&bare).unwrap_err().code, names::U_NO_CONTRACT);
}

// -------------------------------------------------------------------------------------------
// §9.12 H4: determinism of pure crypto

fn bytes() -> Ty {
    Ty::Slice(Box::new(Ty::Int(IntTy::U8)))
}

fn byte_seq() -> Ty {
    Ty::Seq(Box::new(Ty::Int(IntTy::U8)))
}

fn rec_local(f: &Func, k: usize) -> Spec {
    s_local(LocalId(k as u32), f.locals[k].ty.clone())
}

fn host_result() -> Spec {
    s_lift(s_result(Ty::Int(IntTy::I64)))
}

/// H2 with the success range `result == k`.
fn h2(k: i128) -> Spec {
    s_or(s_and(s_le(s_int(-4095), host_result()), s_le(host_result(), s_int(-1))), s_eq(host_result(), s_int(k)))
}

/// H3 for the buffer local `buf` of `f` and the window `[a, b)` (ch. 03 §6.2).
fn h3(f: &Func, buf: usize, a: Spec, b: Spec) -> Spec {
    let out = || s_view(rec_local(f, buf));
    let old_out = || s_view(s_old(rec_local(f, buf)));
    let guard = s_and(s_and(s_le(s_int(0), a.clone()), s_le(a.clone(), b.clone())), s_le(b.clone(), s_len(old_out())));
    let then = s_and(
        s_and(s_eq(s_len(out()), s_len(old_out())), s_eq(s_subrange(out(), s_int(0), a.clone()), s_subrange(old_out(), s_int(0), a))),
        s_eq(s_subrange(out(), b.clone(), s_len(out())), s_subrange(old_out(), b, s_len(old_out()))),
    );
    let otherwise = s_and(s_eq(out(), old_out()), s_lt(host_result(), s_int(0)));
    s_if(guard, then, otherwise)
}

/// `os_x25519_public(sk, out)` with success `result == 1`, the window `[0, 1)` and
/// `result >= 0 ==> written(out) == x_of(sk@)`, or `x_of(prefix(sk@, 0))` when `prefix`
/// names the used-prefix function (`lossy` for one that is not).
fn x25519(pb: &mut ProgramBuilder, prefix: Option<&str>) -> FnId {
    let mut fb = SpecFnBuilder::new("main", "x_of", byte_seq());
    let s = fb.param("s", byte_seq());
    let body = fb.var(s);
    let x_of = pb.add_spec_fn(fb.finish(None, body));
    let mut rec = intrinsic_func(Intrinsic::Host(HostOp::X25519Public));
    let mut arg = s_view(rec_local(&rec, 0));
    if let Some(name) = prefix {
        let mut fb = SpecFnBuilder::new("main", name, byte_seq());
        let s = fb.param("s", byte_seq());
        fb.param("n", Ty::MathInt);
        let body = fb.var(s);
        let pid = pb.add_spec_fn(fb.finish(None, body));
        arg = s_call(pid, vec![arg, s_int(0)], byte_seq());
    }
    let written = s_subrange(s_view(rec_local(&rec, 1)), s_int(0), s_int(1));
    let h4 = s_implies(s_ge(host_result(), s_int(0)), s_eq(written, s_call(x_of, vec![arg], byte_seq())));
    let window = h3(&rec, 1, s_int(0), s_int(1));
    for prop in [h2(1), window, h4] {
        rec.ensures.push(Clause { prop, origin: ClauseOrigin::Intrinsic, span: Span::DUMMY });
    }
    pb.add_fn(rec)
}

/// `fn twice(sk: &[u8], sk2: &[u8], a: &mut [u8], b: &mut [u8]) -> i64
///   requires a.len() == 1 && b.len() == 1  ensures result >= 0 ==> a@ == b@
/// { let r1 = os_x25519_public(sk, a); let r2 = os_x25519_public(sk or sk2, b);
///   if r1 >= 0 { if r2 >= 0 { return 0 } } return -1 }`
fn twice(same_key: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let x = x25519(&mut pb, None);
    let mut f = FnBuilder::new("main", "twice", Ty::Int(IntTy::I64));
    let sk = f.param("sk", bytes(), ParamMode::Ref);
    let sk2 = f.param("sk2", bytes(), ParamMode::Ref);
    let a = f.param("a", bytes(), ParamMode::RefMut);
    let b = f.param("b", bytes(), ParamMode::RefMut);
    let r1 = f.local("r1", Ty::Int(IntTy::I64));
    let r2 = f.local("r2", Ty::Int(IntTy::I64));
    let c1 = f.local("c1", Ty::Bool);
    let c2 = f.local("c2", Ty::Bool);
    let pre = s_and(s_eq(s_len(s_view(f.var(a))), s_int(1)), s_eq(s_len(s_view(f.var(b))), s_int(1)));
    f.requires(pre);
    let res = f.result();
    let post = s_implies(s_ge(s_lift(res), s_int(0)), s_eq(s_view(f.var(a)), s_view(f.var(b))));
    f.ensures(post);
    let key2 = if same_key { sk } else { sk2 };
    let body = vec![
        call(Some(r1), x, vec![Arg::Shared(pl(sk)), Arg::Mut(pl(a))]),
        call(Some(r2), x, vec![Arg::Shared(pl(key2)), Arg::Mut(pl(b))]),
        let_(c1, bin(BinOp::Ge, copy(r1), cint(0, IntTy::I64))),
        if_(
            copy(c1),
            vec![let_(c2, bin(BinOp::Ge, copy(r2), cint(0, IntTy::I64))), if_(copy(c2), vec![ret(cint(0, IntTy::I64))], vec![ret(cint(-1, IntTy::I64))])],
            vec![ret(cint(-1, IntTy::I64))],
        ),
    ];
    pb.add_fn(f.finish(body));
    pb.finish()
}

#[test]
fn equal_crypto_inputs_write_equal_bytes() {
    let p = twice(true);
    let obs = ok(&p);
    let bundle = statements(&p, &obs);
    let post = goal(&obs, Class::Postcondition, 0);
    let text = &bundle.goal(&post.id).unwrap().statement;
    assert!(text.contains("((0 : Int) ≤ cr0) → (w0 = (Makoto.V2.Host.os_x25519_public x0_sk))"), "{text}");
    assert!(text.contains("((0 : Int) ≤ cr1) → (w1 = (Makoto.V2.Host.os_x25519_public x0_sk))"), "{text}");
    // The spec function of the clause never reaches the goal: its body would be an axiom.
    assert!(!text.contains("x_of"), "{text}");
    let cx = Cx::short(&p);
    for o in obs.list.iter().filter(|o| o.class == Class::Postcondition) {
        assert_eq!(cx.counterexample(&p, &o.goal), None, "{}", bundle.goal(&o.id).unwrap().statement);
    }
    // False: different keys may write different bytes.
    let p = twice(false);
    let obs = ok(&p);
    let post = goal(&obs, Class::Postcondition, 0);
    assert!(Cx::short(&p).counterexample(&p, &post.goal).is_some());
    // The used prefix is accepted only as `prefix(q@, n)`.
    let with = |name: &str| {
        let mut pb = ProgramBuilder::new("t");
        x25519(&mut pb, Some(name));
        pb.finish()
    };
    assert!(crate::enumerate::admit(&with("prefix"), Rules::V2).is_ok());
    assert_eq!(crate::enumerate::admit(&with("lossy"), Rules::V2).unwrap_err()[0].code, names::U_HOST_CONTRACT_SHAPE);
}

// -------------------------------------------------------------------------------------------
// §9.5 function values: dispatch goals carry the first coercion's span

/// `<name>(y: u32) { g(y); }` with `g` requiring `x < 10`; the front end gives the arm's
/// statements the span of the first coercion of `g`.
fn dispatching(name: &str) -> (Program, Span) {
    let coercion = Span { file: makoto_base::FileId(3), lo: 40, hi: 52 };
    let mut pb = ProgramBuilder::new("t");
    let mut g = FnBuilder::new("main", "g", Ty::Unit);
    let x = g.param("x", u32t(), ParamMode::Value);
    let pre = s_lt(s_lift(g.var(x)), s_int(10));
    g.requires(pre);
    let gid = pb.add_fn(g.finish(vec![ret_unit()]));
    let mut f = FnBuilder::new("main", name, Ty::Unit);
    let y = f.param("y", u32t(), ParamMode::Value);
    let mut func = f.finish(vec![call(None, gid, vec![Arg::Value(copy(y))]), ret_unit()]);
    for s in func.body.as_mut().unwrap() {
        s.span = coercion;
    }
    pb.add_fn(func);
    (pb.finish(), coercion)
}

#[test]
fn dispatch_goals_carry_the_coercion_span() {
    let (p, coercion) = dispatching("{fn#0123456789abcdef}::call");
    let obs = ok(&p);
    let pre = goal(&obs, Class::Precondition, 0);
    assert_eq!(pre.span, coercion);
    assert_eq!(pre.id, "main::{fn#0123456789abcdef}::call#s0.precondition.1");
    // An ordinary function keeps the clause's span.
    let (p, coercion) = dispatching("h");
    let obs = ok(&p);
    assert_ne!(goal(&obs, Class::Precondition, 0).span, coercion);
    assert!(!names::is_dispatch_name("{fn#0123}::call") && !names::is_dispatch_name("{fn#0123456789ABCDEF}::call"));
}

// -------------------------------------------------------------------------------------------
// A1 §11.3: 128-bit integers

/// `fn mul(a: u128, b: u128) -> u128 [requires a, b < 2^64] { let t = a * b; return t }`.
fn wide_product(guarded: bool) -> Program {
    let mut pb = ProgramBuilder::new("t");
    let u128t = Ty::Int(IntTy::U128);
    let mut f = FnBuilder::new("main", "mul", u128t.clone());
    let a = f.param("a", u128t.clone(), ParamMode::Value);
    let b = f.param("b", u128t.clone(), ParamMode::Value);
    let t = f.local("t", u128t);
    if guarded {
        let pre = s_and(s_le(s_lift(f.var(a)), s_int(u64::MAX as i128)), s_le(s_lift(f.var(b)), s_int(u64::MAX as i128)));
        f.requires(pre);
    }
    pb.add_fn(f.finish(vec![let_(t, bin(BinOp::Mul, copy(a), copy(b))), ret(copy(t))]));
    pb.finish()
}

#[test]
fn wide_products_use_the_128_bit_bounds() {
    let two64 = || V::I(BigInt::from(u64::MAX) + 1);
    let max64 = || V::I(BigInt::from(u64::MAX));
    let p = wide_product(true);
    assert!(crate::enumerate::admit(&p, Rules::V1).is_err());
    let obs = ok(&p);
    let o = goal(&obs, Class::Overflow, 0);
    let text = statements(&p, &obs).goal(&o.id).unwrap().statement.clone();
    assert!(text.contains("340282366920938463463374607431768211455"), "{text}");
    let cx = Cx::new(&p);
    // The largest admitted operands keep the product in range; larger ones are not admitted.
    assert_eq!(cx.check(&o.goal, &[("x0_a", max64()), ("x0_b", max64())]), (true, true));
    assert!(!cx.check(&o.goal, &[("x0_a", two64()), ("x0_b", two64())]).0);
    // False without the precondition: 2^64 · 2^64 = 2^128 overflows.
    let p = wide_product(false);
    let obs = ok(&p);
    let o = goal(&obs, Class::Overflow, 0);
    assert_eq!(Cx::new(&p).check(&o.goal, &[("x0_a", two64()), ("x0_b", two64())]), (true, false));
}

#[test]
fn trait_refinement_uses_only_the_declared_domain_and_an_arbitrary_outcome() {
    let mut pb = ProgramBuilder::new("trait");
    let mut f = FnBuilder::new("main", "narrow", u32t());
    let x = f.param("x", u32t(), ParamMode::Value);
    // Even a forged origin must not turn a requirement into an assumption.
    f.requires_from(s_le(s_lift(f.var(x)), s_int(1)), ClauseOrigin::Refinement);
    f.ensures(s_le(s_lift(f.result()), s_int(2)));
    let pre = s_le(s_lift(f.var(x)), s_int(2));
    let post = s_le(s_lift(f.result()), s_int(1));
    let mut method = f.finish(vec![ret(cint(0, U32))]);
    let clause = |prop| Clause { prop, origin: ClauseOrigin::Inline, span: Span::DUMMY };
    method.trait_contract = Some(TraitContract { requires: vec![clause(pre)], ensures: vec![clause(post)] });
    let id = pb.add_fn(method);
    let mut p = pb.finish();
    let obs = crate::enumerate_with(&p, Rules::V2).unwrap();
    assert!(crate::enumerate(&p).is_err());
    let cx = Cx::new(&p);
    let input = goal(&obs, Class::ImplContract, 0);
    let output = goal(&obs, Class::ImplContract, 1);
    assert!(input.id.ends_with("#d.impl_contract.1"));
    assert!(output.id.ends_with("#d.impl_contract.2"));
    assert_eq!(cx.check(&input.goal, &[("x0_x", i(2))]), (true, false));
    assert_eq!(cx.check(&output.goal, &[("x0_x", i(1)), ("r0", i(2))]), (true, false));
    assert_eq!(cx.check(&output.goal, &[("x0_x", i(1)), ("r0", i(3))]).0, false);
    // A declaration cannot mention a result in a precondition or smuggle
    // an intrinsic clause into a source method.
    let t = p.fns[id.index()].trait_contract.as_mut().unwrap();
    t.requires[0].origin = ClauseOrigin::Intrinsic;
    assert!(crate::enumerate_with(&p, Rules::V2).is_err());
    let t = p.fns[id.index()].trait_contract.as_mut().unwrap();
    t.requires[0] = t.ensures[0].clone();
    assert!(crate::enumerate_with(&p, Rules::V2).is_err());
}
