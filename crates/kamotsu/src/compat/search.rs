//! Bounded, untrusted candidate search. A possible violation from the interpreter
//! or a ground calculation still has to pass independent native replay.

use super::proof::{refutation, Phase};
use crate::package::Package;
use makoto_core::{LocalId, Program, QName, Spec, Ty, TypeDef};
use makoto_front::surface::Data;
use makoto_interp::{candidate::evaluate, SpecValue};
use makoto_syntax::lexer::{lex, Punct, TokenKind};
use num_bigint::BigInt;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use ukehi::compat::{Context, Entry, Role, Rule};

const BUDGET: usize = 65_536;

fn scalars(old: &Package, new: &Package) -> Vec<BigInt> {
    let mut numbers: BTreeSet<BigInt> = [0.into(), 1.into(), 2.into()].into();
    for pkg in [old, new] {
        for (id, file) in pkg.map.files().filter(|(_, f)| f.path.ends_with(".mkt")) {
            let mut minus = false;
            for t in lex(id, &file.text).tokens {
                if let TokenKind::Int(s) = &t.kind {
                    if let Ok(n) = s.value.parse::<BigInt>() {
                        let mut insert = |n: BigInt| {
                            numbers.insert(&n - 1);
                            numbers.insert(&n + 1);
                            numbers.insert(n);
                        };
                        if minus { insert(-&n); }
                        insert(n);
                    }
                }
                minus = t.kind == TokenKind::Punct(Punct::Minus);
            }
        }
    }
    let mut ordered: Vec<_> = numbers.into_iter().collect();
    // Keep the three specified small elements available even in signed sequence carriers.
    let small = |n: &BigInt| n >= &BigInt::from(0) && n <= &BigInt::from(2);
    ordered.sort_by(|a, b| small(b).cmp(&small(a)).then_with(|| a.magnitude().cmp(b.magnitude())).then_with(|| b.cmp(a)));
    ordered
}

// Bound a generated tree independently of the number of tuples. A nested array or
// nominal record must not cause exponential allocation before the tuple budget starts.
fn pool(ctx: &Context, ty: &Ty, numbers: &[BigInt], limit: usize, nodes: usize, depth: usize) -> Vec<Value> {
    if limit == 0 || nodes == 0 || depth >= 24 { return Vec::new(); }
    let sub = |t: &Ty, count, room| pool(ctx, t, numbers, count, room, depth + 1);
    match ty {
        Ty::Unit => vec![Value::Null],
        Ty::Bool => [json!(false), json!(true)].into_iter().take(limit).collect(),
        Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat => {
            let range = match ty {
                Ty::Int(t) => Some((t.min_big(), t.max_big())),
                _ => None,
            };
            numbers.iter().filter(|n| {
                (!matches!(ty, Ty::MathNat | Ty::BigUint) || **n >= BigInt::from(0))
                    && range.as_ref().is_none_or(|(a,b)| a <= *n && *n <= b)
            }).take(limit).map(|n| Value::String(n.to_string())).collect()
        }
        Ty::Refined(id) => match ctx.program.ty(*id) {
            TypeDef::Refine(r) => sub(&r.base, limit, nodes), _ => Vec::new(),
        },
        Ty::Enum(id) => match ctx.program.ty(*id) {
            TypeDef::Enum(e) => e.variants.iter().take(limit).map(|v| json!([ctx.qualified_type(*id), v])).collect(),
            _ => Vec::new(),
        },
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = ctx.program.ty(*id) else { return Vec::new() };
            let mut fields = serde_json::Map::new();
            let room = (nodes - 1) / s.fields.len().max(1);
            for f in &s.fields {
                let Some(v) = sub(&f.ty, 1, room).into_iter().next() else { return Vec::new() };
                fields.insert(f.name.clone(), v);
            }
            vec![json!([ctx.qualified_type(*id), fields])]
        }
        Ty::Option(t) => std::iter::once(json!(["none"]))
            .chain(sub(t, limit - 1, nodes - 1).into_iter().map(|v| json!(["some", v]))).collect(),
        Ty::Seq(t) | Ty::Slice(t) | Ty::Array(t, _) => {
            let lengths = match ty { Ty::Array(_, n) => *n..=*n, _ => 0..=2 };
            let xs = sub(t, 3, (nodes - 1) / 2);
            let mut values = Vec::new();
            for n in lengths {
                match n {
                    0 => values.push(json!([])),
                    1 => values.extend(xs.iter().map(|x| json!([x]))),
                    2 => {
                        for a in &xs {
                            for b in &xs { values.push(json!([a,b])); }
                        }
                    }
                    _ => {}
                }
            }
            values.truncate(limit);
            values
        }
        // [0.2] No candidate values: compatibility search of these types is not supported in 0.1.
        Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) | Ty::MathMap(..) | Ty::MathSet(_) => Vec::new(),
    }
}

fn encode(ctx: &Context, old: &Program, value: SpecValue) -> Option<Value> {
    // OLD's type table is the initial segment of the comparison table.
    Some(match value {
        SpecValue::Int(n) => Value::String(n.to_string()),
        SpecValue::Unit => Value::Null,
        SpecValue::Bool(b) => Value::Bool(b),
        SpecValue::Seq(xs) => Value::Array(xs.iter().cloned().map(|x| encode(ctx, old, x)).collect::<Option<_>>()?),
        SpecValue::Option(None) => json!(["none"]),
        SpecValue::Option(Some(v)) => json!(["some", encode(ctx, old, (*v).clone())?]),
        SpecValue::Enum(id, i) => {
            let TypeDef::Enum(e) = old.ty(id) else { return None };
            json!([ctx.qualified_type(id)?, e.variants.get(i as usize)?])
        }
        SpecValue::Struct(id, xs) => {
            let TypeDef::Struct(s) = old.ty(id) else { return None };
            let mut fields = serde_json::Map::new();
            for (f, v) in s.fields.iter().zip(xs.iter()) {
                fields.insert(f.name.clone(), encode(ctx, old, v.clone())?);
            }
            json!([ctx.qualified_type(id)?, fields])
        }
        // [0.2] Not encodable by the 0.1 compatibility search.
        SpecValue::Variant(..) | SpecValue::Map(_) | SpecValue::Set(_) | SpecValue::Opaque(..) => return None,
    })
}

fn sealed<'a>(ctx: &'a Context, e: &'a Entry, old: &'a Package) -> impl Iterator<Item = Vec<Value>> + 'a {
    let p = old.program();
    let name = QName::new(&e.key.1, &e.key.2);
    old.front.surface.declarations.values().filter_map(move |decl| {
        let Data::Example { observation, target, .. } = &decl.data else { return None };
        if *target != name { return None; }
        let value = |s: &Spec| encode(ctx, p, evaluate(p, s, &[], &[], None)?);
        e.binders.iter().map(|b| match b.role {
            Role::Entry(i) => value(&observation.args.get(i)?.before),
            Role::Final(i) => value(observation.args.get(i)?.after.as_ref()?),
            Role::Result => match &observation.outcome { Some(s) => value(s), None => Some(Value::Null) },
            Role::Base => None,
        }).collect()
    })
}

// Decode scalar and sequence slots for the interpreter filter. Nominal values
// can use different side-local type IDs and field orders; the exact goal and
// typed refutation path below also works without this optimization.
fn simple(v: &Value) -> Option<SpecValue> {
    match v {
        Value::Null => Some(SpecValue::Unit),
        Value::Bool(b) => Some(SpecValue::Bool(*b)),
        Value::String(s) => Some(SpecValue::Int(s.parse().ok()?)),
        Value::Array(xs) => Some(SpecValue::seq(xs.iter().map(simple).collect::<Option<_>>()?)),
        _ => None,
    }
}

type Locals = Vec<(LocalId, SpecValue)>;

fn frame(e: &Entry, params: &[LocalId], tuple: &[Value]) -> Option<(Locals, Locals, Option<SpecValue>)> {
    let mut entry = Vec::new();
    let mut finals = Vec::new();
    let mut result = None;
    for (b, v) in e.binders.iter().zip(tuple) {
        let v = simple(v)?;
        match b.role {
            Role::Entry(i) => entry.push((*params.get(i)?, v)),
            Role::Final(i) => finals.push((*params.get(i)?, v)),
            Role::Result => result = Some(v),
            Role::Base => return None,
        }
    }
    Some((entry, finals, result))
}

/// Some(false) rules out a tuple for search only. Some(true) suggests spending
/// a proof attempt even if ground reduction of the closed clause is undecided.
fn suggests(e: &Entry, what: &str, tuple: &[Value], old: &Program, new: &Program) -> Option<bool> {
    let name = QName::new(&e.key.1, &e.key.2);
    if e.rule == Rule::SpecEquality {
        let eval = |p: &Program| {
            let sf = p.spec_fns.iter().find(|f| f.name == name)?;
            let (entry, _, _) = frame(e, &sf.params, tuple)?;
            evaluate(p, &sf.body, &entry, &[], None)
        };
        return Some(eval(old)? != eval(new)?);
    }
    if e.rule == Rule::Outcome {
        let n = what.strip_prefix("OLD ensures ")?.parse::<usize>().ok()?.checked_sub(1)?;
        let a = old.fns.iter().find(|f| f.name == name)?;
        let b = new.fns.iter().find(|f| f.name == name)?;
        let vars = |f: &makoto_core::Func| frame(e, &f.params.iter().map(|p| p.local).collect::<Vec<_>>(), tuple);
        let (x, y, r) = vars(a)?;
        if evaluate(old, &a.ensures.get(n)?.prop, &x, &y, r.as_ref())?.as_bool()? { return Some(false); }
        let (x, y, r) = vars(b)?;
        for clause in &b.ensures {
            if !evaluate(new, &clause.prop, &x, &y, r.as_ref())?.as_bool()? { return Some(false); }
        }
        return Some(true);
    }
    None
}

type Found = (Vec<Value>, Phase, Vec<u8>);

pub(super) fn find(ctx: &Context, i: usize, old: &Package, new: &Package) -> Option<Found> {
    let e = ctx.entries.get(i)?;
    if !e.rule.is_public_preservation()
        || std::env::var_os("KAMOTSU_COMPAT_NO_SEARCH").as_deref() == Some(std::ffi::OsStr::new("1")) { return None; }
    let definitions = ukehi::DefinitionBodies::from_program(&ctx.program).ok()?;
    let what = &ctx.obligations.list.get(i)?.description;
    let mut try_tuple = |tuple: &[Value]| -> Option<Found> {
        let suggestion = suggests(e, what, tuple, old.program(), new.program());
        if suggestion == Some(false) { return None; }
        let closed = refutation(ctx, &e.id, tuple).ok()?;
        if !tuple.is_empty() {
            let mut check = closed.obligations.list.first()?.goal.clone();
            definitions.compute(&mut check);
            if check.claim == ukehi::term::Term::False { return None; }
            if !check.claim.is_true() && suggestion != Some(true) { return None; }
        }
        let phase = Phase::comparison(&closed).ok()?;
        let bytes = phase.produce(0).ok()?;
        Some((tuple.to_vec(), phase, bytes))
    };
    if e.binders.is_empty() { return try_tuple(&[]); }
    if e.binders.len() > 64 { return None; }
    let mut left = BUDGET;
    for tuple in sealed(ctx, e, old) {
        if left == 0 { return None; }
        left -= 1;
        if let Some(hit) = try_tuple(&tuple) { return Some(hit); }
    }
    let numbers = scalars(old, new);
    let pools: Vec<_> = e.binders.iter().map(|b| pool(ctx, &b.ty, &numbers, BUDGET, 256, 0)).collect();
    if pools.iter().any(Vec::is_empty) { return None; }
    let mut suffix = vec![0; pools.len()+1];
    for i in (0..pools.len()).rev() { suffix[i] = suffix[i+1] + pools[i].len() - 1; }
    let mut tuple = Vec::with_capacity(pools.len());
    // Diagonal products reach independent final states without exhausting an
    // entire earlier binder's domain first. Each index is its value's seed rank.
    for cost in 0..=suffix[0] {
        if left == 0 { break; }
        if let Some(hit) = products(&pools, &suffix, cost, &mut tuple, &mut left, &mut try_tuple) { return Some(hit); }
    }
    None
}

fn products(
    pools: &[Vec<Value>], suffix: &[usize], cost: usize, tuple: &mut Vec<Value>,
    left: &mut usize, visit: &mut impl FnMut(&[Value]) -> Option<Found>,
) -> Option<Found> {
    let Some((xs, rest)) = pools.split_first() else {
        *left -= 1;
        return visit(tuple);
    };
    for i in cost.saturating_sub(suffix[1])..=cost.min(xs.len() - 1) {
        if *left == 0 { break; }
        tuple.push(xs[i].clone());
        let hit = products(rest, &suffix[1..], cost - i, tuple, left, visit);
        tuple.pop();
        if hit.is_some() { return hit; }
    }
    None
}
