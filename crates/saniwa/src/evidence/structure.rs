//! Iterative validation on indices. Work depends on the encoded DAG, not its expansion.
//! Context-sensitive checks use summaries of each node's *requirements*, which are tested
//! independently at every declaration root and at the proof.

use super::*;
use std::{collections::BTreeMap, rc::Rc};

fn get<T>(table: &[T], i: u32) -> Result<&T> {
    table
        .get(i as usize)
        .ok_or_else(|| error(STRUCTURE, "out-of-range or forward table reference"))
}

fn bound(size: usize, max: usize) -> Result<()> {
    if size <= max {
        Ok(())
    } else {
        Err(error(LIMIT, "evidence exceeds a structural profile limit"))
    }
}

pub(super) fn validate(ev: &Evidence, limits: Limits) -> Result<()> {
    bound(ev.goal.id.len(), limits.bytes)?;
    bound(ev.names.len(), limits.names)?;
    bound(ev.levels.len(), limits.levels)?;
    bound(ev.exprs.len(), limits.exprs)?;
    bound(ev.decls.len(), limits.decls)?;
    let name_ids = name_identities(&ev.names, limits)?;
    let levels = level_requirements(&ev.levels, &name_ids, limits)?;
    let facts = expression_requirements(ev, &levels, limits)?;

    for (d, decl) in ev.decls.iter().enumerate() {
        bound(decl.lp.len(), limits.universes)?;
        let mut scope = Vec::with_capacity(decl.lp.len());
        for &name in &decl.lp {
            scope.push(*get(&name_ids, name)?);
        }
        scope.sort_unstable();
        if scope.windows(2).any(|w| w[0] == w[1]) {
            return Err(error(STRUCTURE, "duplicate declaration universe parameter"));
        }
        get(&facts, decl.ty)?.check_root(d, &scope)?;
        get(&facts, decl.val)?.check_root(d, &scope)?;
    }
    get(&facts, ev.proof)?.check_root(ev.decls.len(), &[])?;
    reachable(ev)
}

// Wire tables need not be maximally interned. Distinct indices can denote the
// same structural Name, so comparing lp and parameter references by index is unsound.
fn name_identities(names: &[Name], limits: Limits) -> Result<Vec<u32>> {
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    enum Component<'a> {
        Str(&'a str),
        Num(u32),
    }

    if !matches!(names.first(), Some(Name::Anonymous)) {
        return Err(error(STRUCTURE, "name zero must be anonymous"));
    }
    let mut seen = BTreeMap::new();
    let mut identities = vec![0];
    for (i, name) in names.iter().enumerate().skip(1) {
        let (parent, component) = match name {
            Name::Anonymous => return Err(error(STRUCTURE, "repeated anonymous name")),
            Name::Str(p, s) => {
                bound(s.len(), limits.component)?;
                (*p, Component::Str(s))
            }
            Name::Num(p, n) => (*p, Component::Num(*n)),
        };
        let key = (*get(&identities, parent)?, component);
        identities.push(*seen.entry(key).or_insert(i as u32));
    }
    Ok(identities)
}

#[derive(Clone, Default)]
struct Params(Option<Rc<[u32]>>);

impl Params {
    fn members(&self) -> &[u32] {
        self.0.as_deref().unwrap_or(&[])
    }

    /// Children usually have no parameters or the same few. Share the immutable sets
    /// on those paths. No legal declaration can bind more than the profile allows.
    fn include(&mut self, other: &Params, limits: Limits) -> Result<()> {
        let a = self.members();
        let b = other.members();
        if b.is_empty() || std::ptr::eq(a, b) {
            return Ok(());
        }
        if a.iter().all(|x| b.binary_search(x).is_ok()) {
            *self = other.clone();
        } else if !b.iter().all(|x| a.binary_search(x).is_ok()) {
            let mut set = Vec::with_capacity(a.len() + b.len());
            set.extend_from_slice(a);
            set.extend_from_slice(b);
            set.sort_unstable();
            set.dedup();
            if set.len() > limits.universes {
                return Err(error(
                    STRUCTURE,
                    "a term uses more universe parameters than a root can bind",
                ));
            }
            self.0 = Some(set.into());
        }
        Ok(())
    }
}

fn level_requirements(nodes: &[Level], names: &[u32], limits: Limits) -> Result<Vec<Params>> {
    let mut params: Vec<Params> = Vec::with_capacity(nodes.len());
    for level in nodes {
        let used = match *level {
            Level::Zero => Params::default(),
            Level::Param(n) => Params(Some(Rc::from([*get(names, n)?]))),
            Level::Succ(l) => get(&params, l)?.clone(),
            Level::Max(a, b) | Level::IMax(a, b) => {
                let mut set = get(&params, a)?.clone();
                set.include(get(&params, b)?, limits)?;
                set
            }
        };
        params.push(used);
    }
    Ok(params)
}

impl Expr {
    /// (child, enters binder body), in wire order. Never crosses an auxiliary reference.
    fn children(&self) -> impl Iterator<Item = (u32, bool)> {
        let children = match *self {
            Self::App(f, a) => [Some((f, false)), Some((a, false)), None],
            Self::Lambda(_, t, b) | Self::Forall(_, t, b) => {
                [Some((t, false)), Some((b, true)), None]
            }
            Self::Let(_, t, v, b) => [Some((t, false)), Some((v, false)), Some((b, true))],
            Self::Proj(_, _, e) => [Some((e, false)), None, None],
            _ => [None; 3],
        };
        children.into_iter().flatten()
    }

    fn name(&self) -> Option<u32> {
        match *self {
            Self::Const(n, _)
            | Self::Lambda(n, ..)
            | Self::Forall(n, ..)
            | Self::Let(n, ..)
            | Self::Proj(n, ..) => Some(n),
            _ => None,
        }
    }

    fn levels(&self) -> &[u32] {
        match self {
            Self::Sort(l) => std::slice::from_ref(l),
            Self::Const(_, ls) | Self::Aux(_, ls) => ls,
            _ => &[],
        }
    }
}

#[derive(Default, Clone, Copy)]
pub(super) struct Dimensions {
    height: u32,
    binders: u32,
}

impl Dimensions {
    pub(super) fn of(
        expr: &Expr,
        lookup: impl Fn(u32) -> Option<Self>,
        limits: Limits,
    ) -> Result<Self> {
        let mut out = Self {
            height: 1,
            binders: 0,
        };
        for (i, binder) in expr.children() {
            let child = lookup(i)
                .ok_or_else(|| error(STRUCTURE, "out-of-range or forward expression reference"))?;
            out.height = out.height.max(child.height + 1);
            out.binders = out.binders.max(child.binders + u32::from(binder));
        }
        bound(out.height as usize, limits.height)?;
        bound(out.binders as usize, limits.binders)?;
        Ok(out)
    }
}

#[derive(Default)]
struct Facts {
    demand: u64,    // number of binders needed outside this node
    aux_count: u32, // shortest prefix of auxiliary declarations it may refer to
    dimensions: Dimensions,
    params: Params,
}

impl Facts {
    fn check_root(&self, prefix: usize, scope: &[u32]) -> Result<()> {
        if self.demand != 0 {
            return Err(error(
                STRUCTURE,
                "loose bound variable at declaration or proof root",
            ));
        }
        if self.aux_count as usize > prefix {
            return Err(error(STRUCTURE, "forward or cyclic auxiliary reference"));
        }
        if !self
            .params
            .members()
            .iter()
            .all(|n| scope.binary_search(n).is_ok())
        {
            return Err(error(
                STRUCTURE,
                "unbound universe parameter at declaration or proof root",
            ));
        }
        Ok(())
    }
}

fn expression_requirements(ev: &Evidence, levels: &[Params], limits: Limits) -> Result<Vec<Facts>> {
    let mut facts: Vec<Facts> = Vec::with_capacity(ev.exprs.len());
    for expr in &ev.exprs {
        let mut node = Facts {
            dimensions: Dimensions::of(
                expr,
                |i| facts.get(i as usize).map(|f| f.dimensions),
                limits,
            )?,
            ..Facts::default()
        };
        match expr {
            Expr::BVar(i) => {
                node.demand = i
                    .checked_add(1)
                    .ok_or_else(|| error(FORMAT, "invalid bvar index"))?;
            }
            Expr::Aux(d, _) => {
                get(&ev.decls, *d)?;
                node.aux_count = *d + 1;
            }
            Expr::Nat(digits) => {
                bound(digits.len(), limits.digits)?;
                check_natural(digits)?;
            }
            Expr::Str(s) => bound(s.len(), limits.string)?,
            Expr::Proj(_, k, _) if *k > i64::MAX as u64 => {
                return Err(error(
                    FORMAT,
                    "projection index exceeds the canonical integer range",
                ));
            }
            _ => (),
        }
        if let Some(name) = expr.name() {
            get(&ev.names, name)?;
        }
        bound(expr.levels().len(), limits.universes)?;
        for &l in expr.levels() {
            node.params.include(get(levels, l)?, limits)?;
        }
        for (child, binder) in expr.children() {
            let child = get(&facts, child)?;
            node.demand = node
                .demand
                .max(child.demand.saturating_sub(u64::from(binder)));
            node.aux_count = node.aux_count.max(child.aux_count);
            node.params.include(&child.params, limits)?;
        }
        facts.push(node);
    }
    Ok(facts)
}

#[derive(Clone, Copy)]
enum Ref {
    Name(u32),
    Level(u32),
    Expr(u32),
    Decl(u32),
}

/// All indices and auxiliary ordering have already been checked. Mark on first discovery
/// to bound the stack by total table size even on a diamond-shaped term.
fn reachable(ev: &Evidence) -> Result<()> {
    let mut names = vec![false; ev.names.len()];
    let mut levels = vec![false; ev.levels.len()];
    let mut exprs = vec![false; ev.exprs.len()];
    let mut decls = vec![false; ev.decls.len()];
    let mut stack = vec![Ref::Expr(ev.proof)];
    exprs[ev.proof as usize] = true;
    while let Some(entry) = stack.pop() {
        let mut visit = |r: Ref| {
            let (seen, i) = match r {
                Ref::Name(i) => (&mut names, i),
                Ref::Level(i) => (&mut levels, i),
                Ref::Expr(i) => (&mut exprs, i),
                Ref::Decl(i) => (&mut decls, i),
            };
            if !std::mem::replace(&mut seen[i as usize], true) {
                stack.push(r);
            }
        };
        match entry {
            Ref::Expr(i) => {
                let e = &ev.exprs[i as usize];
                if let Some(n) = e.name() {
                    visit(Ref::Name(n));
                }
                if let Expr::Aux(d, _) = e {
                    visit(Ref::Decl(*d));
                }
                for &l in e.levels() {
                    visit(Ref::Level(l));
                }
                for (c, _) in e.children() {
                    visit(Ref::Expr(c));
                }
            }
            Ref::Decl(i) => {
                let d = &ev.decls[i as usize];
                for &n in &d.lp {
                    visit(Ref::Name(n));
                }
                visit(Ref::Expr(d.ty));
                visit(Ref::Expr(d.val));
            }
            Ref::Level(i) => match ev.levels[i as usize] {
                Level::Zero => (),
                Level::Param(n) => visit(Ref::Name(n)),
                Level::Succ(l) => visit(Ref::Level(l)),
                Level::Max(a, b) | Level::IMax(a, b) => {
                    visit(Ref::Level(a));
                    visit(Ref::Level(b));
                }
            },
            Ref::Name(i) => match &ev.names[i as usize] {
                Name::Anonymous => (),
                Name::Str(n, _) | Name::Num(n, _) => visit(Ref::Name(*n)),
            },
        }
    }
    if [&names, &levels, &exprs, &decls]
        .iter()
        .any(|table| table.contains(&false))
    {
        return Err(error(
            STRUCTURE,
            "evidence contains entries unreachable from the proof",
        ));
    }
    Ok(())
}
