//! Source and policy facts of the two independently compiled frozen closures.

use crate::package::frozen::{Frozen, Kind};
use crate::package::Package;
use crate::prove::Generated;
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use makoto_core::{Program, QName, Ty};
use makoto_front::refs::{ItemKind, Site};
use makoto_front::surface::{self, Comparison, Data, Finding, Surface, Unknown};
use serde_json::{json, Value};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// The proof-only merge needs a name for the synthetic library entry too.
pub(super) fn owners(f: &Frozen) -> BTreeMap<String, String> {
    let mut map: BTreeMap<_, _> = f.closure.nodes.iter().flat_map(|node| {
        node.modules.iter().map(|m| (m.clone(), node.name.clone()))
    }).collect();
    if f.closure.kind == Kind::Library {
        map.insert("main".into(), f.closure.root.clone());
    }
    map
}

fn source_surface<'a>(f: &Frozen, pkg: &'a Package) -> Cow<'a, Surface> {
    if f.closure.kind == Kind::Library {
        let mut s = pkg.front.surface.clone();
        s.modules.remove("main");
        s.declarations.retain(|q, _| q.module != "main");
        Cow::Owned(s)
    } else {
        Cow::Borrowed(&pkg.front.surface)
    }
}

/// Use the Ofuda spelling and order of OLD's sealed interface records.
pub(super) fn baseline(old: &Frozen, pkg: &Package, base: Digest) -> Digest {
    let interfaces: Vec<_> = pkg.interfaces.iter()
        .map(|i| json!({"module": i.module, "digest": i.digest})).collect();
    let value = json!(["makoto.compat-baseline.v1", [
        old.id, old.closure.root, old.closure.version, pkg.policy().digest(), interfaces,
        base, "source-substitution/1",
    ]]);
    digest(DigestKind::Source, to_canonical(&value).expect("canonical baseline").as_bytes())
}

fn fact(delta: &mut Comparison, owner: &str, name: &str, rule: &str, old: Value, new: Value) {
    delta.breaks.push(Finding {
        key: (owner.into(), String::new(), name.into(), "manifest".into()),
        rule: rule.into(),
        old: old.as_str().map(str::to_owned).unwrap_or_else(|| old.to_string()),
        new: new.as_str().map(str::to_owned).unwrap_or_else(|| new.to_string()),
    });
}

fn effects(pkg: &Package, owners: &BTreeMap<String, String>) -> BTreeMap<String, BTreeSet<&'static str>> {
    let mut map = BTreeMap::<String, BTreeSet<_>>::new();
    for f in pkg.program().fns.iter().filter(|f| f.intrinsic.is_none()) {
        if let Some(owner) = owners.get(&f.name.module) {
            map.entry(owner.clone()).or_default().extend(f.effects.iter().map(|e| e.name()));
        }
    }
    map
}

/// A consuming package's R14 walk treats the alias as foreign. It records each
/// item's owner and opens foreign transparent aliases, stopping at other items.
fn alias_exposures(pkg: &Package, owners: &BTreeMap<String, String>) -> Result<BTreeMap<QName, BTreeSet<String>>, String> {
    let refs = &pkg.front.references;
    let mut targets = BTreeMap::<usize, Vec<usize>>::new();
    for r in &refs.references {
        if let Site::Declaration(i) = r.site {
            targets.entry(i).or_default().push(r.target);
        }
    }
    let mut out = BTreeMap::new();
    for (i, alias) in refs.items.iter().enumerate().filter(|(_, a)| a.public && a.kind == ItemKind::Alias) {
        let mut seen = BTreeSet::new();
        let mut stack = vec![i];
        let mut exposed = BTreeSet::new();
        while let Some(at) = stack.pop() {
            if seen.insert(at) {
                let item = &refs.items[at];
                let owner = owners.get(&item.name.module).ok_or_else(|| format!("alias {alias_name} exposes an item without an owner: {}", item.name, alias_name = alias.name))?;
                exposed.insert(owner.clone());
                if item.kind == ItemKind::Alias {
                    stack.extend(targets.get(&at).into_iter().flatten().copied());
                }
            }
        }
        out.insert(alias.name.clone(), exposed);
    }
    Ok(out)
}

const POLICY_FIELDS: &[&str] = &[
    "minimum_stage", "positive_examples", "negative_examples", "families",
    "empty_ledger", "verified_dependencies", "public_contracts_in_spec_files",
    "sequential_only", "capabilities",
];

pub(super) fn compare(old: &Frozen, a: &Package, new: &Frozen, b: &Package) -> Result<Comparison, String> {
    let (ao, bo) = (owners(old), owners(new));
    let (sa, sb) = (source_surface(old, a), source_surface(new, b));
    let mut delta = surface::compare(&sa, &ao, &sb, &bo)?;
    // Front-end revisions before the same-base coercion correction returned structural
    // findings for these slots. A name difference alone has no checked refutation.
    for f in std::mem::take(&mut delta.breaks) {
        if refinement_coercion(a, b, &f) {
            delta.unknown.push(Unknown { finding: f, reason: "refinement correspondence on a shared base is unestablished".into() });
        } else if f.rule != "module" {
            delta.breaks.push(f);
        }
    }

    let mut added = BTreeSet::new();
    for node in &old.closure.nodes {
        for module in &node.modules {
            let next = new.closure.nodes.iter().find(|n| n.modules.contains(module));
            if next.map(|n| &n.name) != Some(&node.name) {
                fact(&mut delta, &node.name, &format!("module/{module}"), "module-owner",
                    json!(node.name), json!(next.map(|n| &n.name)));
            }
        }
    }
    for node in &new.closure.nodes {
        for module in &node.modules {
            if !old.closure.nodes.iter().any(|n| n.name == node.name && n.modules.contains(module)) {
                added.insert((node.name.clone(), module.clone()));
            }
        }
    }
    delta.added_modules = added.into_iter().collect();
    let (old_owners, new_owners) = (old.owners(), new.owners());
    let (ae, be) = (effects(a, &ao), effects(b, &bo));
    for (name, n) in &new_owners {
        let prev = old_owners.get(name);
        let empty = BTreeSet::new();
        let grants = prev.map(|p| &p.granted).unwrap_or(&empty);
        if !n.granted.is_subset(grants) {
            let names = |s: &BTreeSet<ofuda::Capability>| json!(s.iter().map(|c| c.as_str()).collect::<Vec<_>>());
            fact(&mut delta, name, "grants", "grants", names(grants), names(&n.granted));
        }
        let empty = BTreeSet::new();
        let (before, after) = (ae.get(name).unwrap_or(&empty), be.get(name).unwrap_or(&empty));
        if !after.is_subset(before) {
            fact(&mut delta, name, "declared-effects", "declared-effects", json!(before), json!(after));
        }
        let Some(p) = prev else { continue };
        if p.kind != n.kind {
            fact(&mut delta, name, "package-kind", "package-kind", json!(p.kind), json!(n.kind));
        }
        if p.strict_dependencies && !n.strict_dependencies {
            fact(&mut delta, name, "strict-dependencies", "strict-dependencies", json!(true), json!(false));
        }
        if !p.public_edges.is_subset(&n.public_edges) {
            fact(&mut delta, name, "public-dependencies", "public-dependencies", json!(p.public_edges), json!(n.public_edges));
        }
        let (previous, next) = (p.policy.to_json(), n.policy.to_json());
        let composed = n.policy.compose(&p.policy).to_json();
        for &field in POLICY_FIELDS {
            if composed[field] != next[field] {
                let rule = format!("policy/{field}");
                fact(&mut delta, name, &rule, &rule, previous[field].clone(), next[field].clone());
            }
        }
    }
    let targets = alias_exposures(b, &bo)?;
    for (alias, before) in alias_exposures(a, &ao)? {
        if ao.get(&alias.module) == bo.get(&alias.module) {
            if let Some(after) = targets.get(&alias) {
                if !after.is_subset(&before) {
                    fact(&mut delta, &ao[&alias.module], &format!("alias-exposure/{alias}"), "alias-exposure", json!(before), json!(after));
                }
            }
        }
    }
    delta.breaks.sort();
    delta.unknown.sort();
    Ok(delta)
}

fn refinement_coercion(a: &Package, b: &Package, finding: &Finding) -> bool {
    let q = QName::new(&finding.key.1, &finding.key.2);
    let slot = |d: &Data| -> Option<Ty> {
        match (d, finding.rule.as_str()) {
            (Data::Callable(c), "result-type") => Some(c.result.clone()),
            (Data::Callable(c), rule) if rule.starts_with("parameter-type/") => {
                c.params.get(rule.strip_prefix("parameter-type/")?.parse::<usize>().ok()?).map(|p| p.1.clone())
            }
            (Data::Struct { fields, .. }, rule) => fields.get(rule.strip_prefix("field-type/")?).map(|f| f.ty.clone()),
            (Data::Alias { target }, "alias-target") => Some(target.clone()),
            (Data::Refinement { base, .. }, "refinement-base") => Some(base.clone()),
            (Data::Constant { ty, .. }, "constant-type") => Some(ty.clone()),
            _ => None,
        }
    };
    let (Some(ad), Some(bd)) = (a.front.surface.declarations.get(&q), b.front.surface.declarations.get(&q)) else { return false };
    // The type-only permutation finding may describe a swap of two refinements
    // of the same base. There too every old argument may remain admissible.
    if finding.rule == "parameter-order" {
        if let (Data::Callable(x), Data::Callable(y)) = (&ad.data, &bd.data) {
            return x.params.len() == y.params.len() && x.params.iter().zip(&y.params).all(|((m,t),(n,u))| {
                m == n && (same_type(a.program(), t, b.program(), u) || same_refined_carrier(a.program(), t, b.program(), u))
            });
        }
    }
    let (Some(t), Some(u)) = (slot(&ad.data), slot(&bd.data)) else { return false };
    same_refined_carrier(a.program(), &t, b.program(), &u)
}

fn same_type(a: &Program, t: &Ty, b: &Program, u: &Ty) -> bool {
    match (t, u) {
        (Ty::Struct(i), Ty::Struct(j)) | (Ty::Enum(i), Ty::Enum(j)) |
        (Ty::Refined(i), Ty::Refined(j)) => a.ty(*i).name() == b.ty(*j).name(),
        (Ty::Array(t, n), Ty::Array(u, m)) => n == m && same_type(a, t, b, u),
        (Ty::Slice(t), Ty::Slice(u)) | (Ty::Option(t), Ty::Option(u)) |
        (Ty::Seq(t), Ty::Seq(u)) => same_type(a, t, b, u),
        _ => t == u,
    }
}

fn same_refined_carrier(a: &Program, t: &Ty, b: &Program, u: &Ty) -> bool {
    match (t, u) {
        (Ty::Array(t, n), Ty::Array(u, m)) if n == m => same_refined_carrier(a, t, b, u),
        (Ty::Slice(t), Ty::Slice(u)) | (Ty::Option(t), Ty::Option(u)) |
        (Ty::Seq(t), Ty::Seq(u)) => same_refined_carrier(a, t, b, u),
        (Ty::Refined(_), _) | (_, Ty::Refined(_)) => {
            match (t.base(a), u.base(b)) {
                (Ty::Struct(i), Ty::Struct(j)) | (Ty::Enum(i), Ty::Enum(j)) => a.ty(*i).name() == b.ty(*j).name(),
                (s, v) if s == t && v == u => false,
                (s, v) => same_type(a, s, b, v) || same_refined_carrier(a, s, b, v),
            }
        }
        _ => false,
    }
}

/// Full source qualification, after native admission and replay. The supplied IDs
/// are successful replays, never the planned ordinary obligation list.
pub(super) fn qualify(
    frozen: &Frozen, pkg: &Package, g: &Generated, kernel: Digest,
    proved: &BTreeSet<String>, previous: Option<&Package>,
) -> Result<(), String> {
    let messages = |d: makoto_base::Diagnostics| d.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join(", ");
    crate::compiler::check_ledger(g).map_err(messages)?;
    if let Some(o) = g.obligations.list.iter().find(|o| !proved.contains(&o.id)) {
        return Err(format!("ordinary obligation {} lacks replayed evidence", o.id));
    }
    for (name, owner) in frozen.owners() {
        if let Some(reason) = owner.policy.static_refusals().into_iter().next() {
            return Err(format!("package `{name}`: {}", reason.message));
        }
    }
    pkg.check_compiler_profile(kernel).map_err(messages)?;

    // The compiler normally exempts test functions from sealed contracts and
    // example minima. Preserve the coverage an OLD non-test already had.
    let mut view = Cow::Borrowed(pkg);
    if let Some(previous) = previous {
        let regular: BTreeSet<_> = previous.program().fns.iter()
            .filter(|f| f.intrinsic.is_none() && f.public && !f.test).map(|f| &f.name).collect();
        for (i, f) in pkg.program().fns.iter().enumerate().filter(|(_, f)| f.public && f.test && regular.contains(&f.name)) {
            let view = view.to_mut();
            view.front.program.fns[i].test = false;
            if !pkg.front.surface.declarations[&f.name].spec_defined {
                view.front.public_without_contract.push(f.name.clone());
            }
        }
    }
    match crate::certify::source_specification_reasons(&view, g).into_iter().next() {
        Some(r) => Err(r.message),
        None => Ok(()),
    }
}

/// Count positive and negative examples of each linked public function, including
/// tests. A closed OLD observation replayed in the comparison is never a NEW example.
fn attained(pkg: &Package, g: &Generated, proved: &BTreeSet<String>) -> BTreeMap<QName, [usize; 2]> {
    let mut attained: BTreeMap<_, _> = pkg.program().fns.iter()
        .filter(|f| f.public && f.intrinsic.is_none()).map(|f| (f.name.clone(), [0, 0])).collect();
    let mut covered = BTreeMap::new();
    for o in g.obligations.list.iter().filter(|o| o.class == ukehi::Class::Example) {
        let all = covered.entry(o.item.as_str()).or_insert(true);
        *all &= proved.contains(&o.id);
    }
    for ex in &pkg.front.examples {
        if let Some(count) = attained.get_mut(&ex.callee_name) {
            if covered.get(ex.example.to_string().as_str()) == Some(&true) {
                count[usize::from(!ex.positive)] += 1;
            }
        }
    }
    attained
}

pub(super) fn counts(
    old: &Package, og: &Generated, old_proved: &BTreeSet<String>,
    new: &Package, ng: &Generated, new_proved: &BTreeSet<String>,
) -> Result<(), String> {
    let after = attained(new, ng, new_proved);
    for (q, before) in attained(old, og, old_proved) {
        if let Some(next) = after.get(&q) {
            for (i, sign) in ["positive", "negative"].iter().enumerate() {
                if next[i] < before[i] {
                    return Err(format!("{q} has fewer proved {sign} examples ({} to {})", before[i], next[i]));
                }
            }
        }
    }
    Ok(())
}
