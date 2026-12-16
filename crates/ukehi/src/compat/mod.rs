//! Side-qualified obligations for comparing validated package interfaces. The caller
//! obtains requests from the typed surface comparison, including OLD sealed observations.
//! Only entries with equal normalized closure digests may be omitted.

mod goals;
mod refute;
mod world;

pub use goals::{Binder, Role, Rule, Side};
pub use refute::refutation;

use crate::{Class, ItemKind, Obligation, Obligations};
use goals::{Pair, Pending};
use makoto_base::Span;
use makoto_core::*;
use makoto_validate::build::{ret_unit, FnBuilder, ProgramBuilder};
use std::collections::BTreeMap;
use world::World;

/// Owner, original module, source item name, declaration kind.
pub type Key = (String, String, String, String);

/// Table identities are local to the supplied side; transparent aliases use their resolved type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Subject {
    Function(FnId),
    SpecFunction(SpecFnId),
    Lemma(LemmaId),
    Type(Ty),
    Example(usize),
}

#[derive(Debug, Clone)]
pub struct Request {
    pub key: Key,
    /// Source path within the declaration for an aggregate type correspondence.
    pub slot: Option<String>,
    pub old: Subject,
    /// For an OLD example this is its target function in NEW.
    pub new: Subject,
}

#[derive(Debug, Clone)]
pub struct Entry {
    pub id: String,
    pub key: Key,
    pub slot: Option<String>,
    pub rule: Rule,
    pub binders: Vec<Binder>,
}

#[derive(Debug, Clone)]
pub struct Context {
    pub program: Program,
    pub obligations: Obligations,
    /// One row per obligation, in exactly the same order.
    pub entries: Vec<Entry>,
    /// Unsupported comparisons in key and slot order. A slot prefixes its reason.
    /// Each prevents a green verdict.
    pub unknown: Vec<(Key, String)>,
    wire_names: BTreeMap<TypeId, String>,
}

impl Context {
    /// Original owner/module::name of a nominal type in this comparison program.
    /// Both sides of a corresponding declaration use this tag in certificate bindings.
    pub fn qualified_type(&self, id: TypeId) -> Option<&str> {
        self.wire_names.get(&id).map(String::as_str)
    }
}

fn checked_type(t: &Ty, p: &Program) -> bool {
    match t {
        Ty::Struct(id) => matches!(p.types.get(id.index()), Some(TypeDef::Struct(_))),
        Ty::Enum(id) => matches!(p.types.get(id.index()), Some(TypeDef::Enum(_))),
        Ty::Refined(id) => matches!(p.types.get(id.index()), Some(TypeDef::Refine(_))),
        Ty::Seq(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) => checked_type(t, p),
        _ => true,
    }
}

fn checked_subject<'a>(s: &Subject, p: &'a Program) -> Result<Option<&'a QName>, String> {
    let q = match s {
        Subject::Function(id) => p.fns.get(id.index()).filter(|f| f.intrinsic.is_none()).map(|f| &f.name),
        Subject::SpecFunction(id) => p.spec_fns.get(id.index()).map(|f| &f.name),
        Subject::Lemma(id) => p.lemmas.get(id.index()).map(|l| &l.name),
        Subject::Example(i) => p.examples.get(*i).map(|e| &e.name),
        Subject::Type(t) if checked_type(t, p) => return Ok(None),
        Subject::Type(_) => None,
    };
    q.map(Some).ok_or_else(|| format!("invalid comparison subject {s:?}"))
}

fn generate(p: &Program, old: &World<'_>, new: &World<'_>, r: &Request,
            names: &BTreeMap<String, (String,String)>) -> Result<(ItemKind, Vec<Pending>), String> {
    use Subject::*;
    let old_name = checked_subject(&r.old, old.source)?;
    let new_name = checked_subject(&r.new, new.source)?;
    if old_name.is_some_and(|q| q.module != r.key.1 || q.name != r.key.2) {
        return Err("OLD item does not match its comparison key".into());
    }
    if let Some(q) = new_name {
        let expected = match r.old {
            Example(i) => Some(&old.source.func(old.source.examples[i].callee).name),
            _ => old_name,
        };
        if expected != Some(q) || names[&old.modules[&q.module]] != names[&new.modules[&q.module]] {
            return Err("NEW item does not correspond to the OLD declaration".into());
        }
    }
    let (kind, pending) = match (&r.old, &r.new) {
        (Function(a), Function(b)) => (ItemKind::Function,
            goals::generate(p, Pair::Function(&old.function(*a), &new.function(*b)), names)?),
        (Lemma(a), Lemma(b)) => (if old.source.lemma(*a).is_axiom() { ItemKind::Axiom } else { ItemKind::Lemma },
            goals::generate(p, Pair::Lemma(&old.lemma(*a), &new.lemma(*b)), names)?),
        (SpecFunction(a), SpecFunction(b)) => (ItemKind::SpecFn,
            goals::generate(p, Pair::Spec(p.spec_fn(old.spec_id(*a)), p.spec_fn(new.spec_id(*b))), names)?),
        (Type(a), Type(b)) => {
            let (mut a, mut b) = (a.clone(), b.clone());
            old.ty(&mut a);
            new.ty(&mut b);
            (ItemKind::RefinementType, goals::generate(p, Pair::Type(a, b), names)?)
        }
        (Example(i), Function(b)) => {
            let e = old.example(*i);
            (ItemKind::Example, goals::generate(p, Pair::Example(&e, &old.function(e.callee), &new.function(*b)), names)?)
        }
        _ => return Err("mismatched comparison subjects".into()),
    };
    Ok((kind, pending))
}

/// Build one proof-only Core program and generate all requested obligations against it.
/// Owners must cover both programs' modules (including the entry module). An invalid
/// program or request key is an error. Unsupported carrier correspondence is local to
/// its entry and is reported in `Context::unknown`.
pub fn build(old_program: &Program, old_owners: &BTreeMap<String, String>,
             new_program: &Program, new_owners: &BTreeMap<String, String>,
             requests: &[Request]) -> Result<Context, String> {
    build_with_rules(old_program, old_owners, new_program, new_owners, requests, crate::Rules::V1)
}

/// As in [`build`], using the same rules as both ordinary qualification phases.
pub fn build_with_rules(old_program: &Program, old_owners: &BTreeMap<String, String>,
                        new_program: &Program, new_owners: &BTreeMap<String, String>,
                        requests: &[Request], rules: crate::Rules) -> Result<Context, String> {
    let validate = |p: &Program| makoto_validate::validate(p).map_err(|ds| ds.into_iter()
        .map(|d| format!("{} {}", d.code, d.message)).collect::<Vec<_>>().join("\n"));
    validate(old_program)?;
    validate(new_program)?;
    let old = World::new(old_program, old_owners, "old", 0, 0)?;
    let new = World::new(new_program, new_owners, "new", old_program.types.len() as u32, old_program.spec_fns.len() as u32)?;
    let mut builder = ProgramBuilder::new("compat");
    let main = builder.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    builder.set_entry(main);
    let mut program = builder.finish();
    let mut names = BTreeMap::new();
    for (world, owners) in [(&old, old_owners), (&new, new_owners)] {
        world.add_definitions(&mut program);
        for (module, renamed) in &world.modules {
            names.insert(renamed.clone(), (owners[module].clone(), module.clone()));
        }
    }
    validate(&program)?;
    let wire_names = program.types.iter().enumerate().map(|(i,t)| {
        let q = t.name();
        let (owner, module) = &names[&q.module];
        (TypeId(i as u32), format!("{owner}/{module}::{}", q.name))
    }).collect();
    let mut ctx = Context {
        program, wire_names, obligations: Obligations { list: vec![], ledger: vec![], rules }, entries: vec![], unknown: vec![],
    };
    let _bounds = crate::render::SliceBounds::enter(&ctx.program, rules);
    let mut ordered: Vec<_> = requests.iter().collect();
    ordered.sort_by_key(|r| (&r.key, &r.slot));
    if ordered.windows(2).any(|rs| rs[0].key == rs[1].key && rs[0].slot == rs[1].slot) {
        return Err("duplicate compatibility request key".into());
    }
    let mut counters = BTreeMap::new();
    for r in ordered {
        if !old.modules.contains_key(&r.key.1) || old_owners.get(&r.key.1) != Some(&r.key.0) {
            return Err(format!("invalid owner of comparison key {:?}", r.key));
        }
        let item = format!("{}::{}", old.modules[&r.key.1], r.key.2);
        let (kind, goals) = match generate(&ctx.program, &old, &new, r, &names) {
            Ok(rows) => rows,
            Err(reason) => {
                let reason = match &r.slot {
                    Some(slot) => format!("{slot}: {reason}"),
                    None => reason,
                };
                ctx.unknown.push((r.key.clone(), reason));
                continue;
            }
        };
        for row in goals {
            let n = counters.entry((item.clone(), row.class)).or_insert(0u32);
            *n += 1;
            let id = format!("{item}#d.{}.{n}", row.class.as_str());
            if crate::parse_id(&id).is_none() { return Err(format!("invalid comparison goal id {id}")); }
            ctx.entries.push(Entry { id: id.clone(), key: r.key.clone(), slot: r.slot.clone(), rule: row.rule, binders: row.binders });
            ctx.obligations.list.push(Obligation {
                id, class: row.class, item: item.clone(), item_kind: kind, site: None, span: Span::DUMMY,
                description: row.description, hint: None, depends_on: vec![], goal: row.goal,
            });
        }
    }
    Ok(ctx)
}

/// Provenance for qualification of an ordinary regenerated obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance { Declaration, Body, BodyExit, Example }

/// Identify a return site without depending on descriptions, source spans or proof scripts.
fn is_return(block: &[Stmt], site: Site) -> bool {
    block.iter().any(|s| match &s.kind {
        StmtKind::Return { .. } => s.site == site,
        StmtKind::If { then_block, else_block, .. } => is_return(then_block, site) || is_return(else_block, site),
        StmtKind::While { head, body, .. } => is_return(head, site) || is_return(body, site),
        StmtKind::Switch { arms, .. } => arms.iter().any(|a| is_return(&a.body, site)),
        _ => false,
    })
}

/// Read ordinary provenance from the Core site and Ukehi's typed item and class.
/// All goals of a spec function/refinement belong to specification-level qualification.
pub fn provenance(p: &Program, o: &Obligation) -> Provenance {
    match (o.item_kind, o.site) {
        (ItemKind::Example, _) => Provenance::Example,
        (ItemKind::Lemma, None) if o.class == Class::Lemma => Provenance::BodyExit,
        (ItemKind::Function, Some(site)) if p.fns.iter().any(|f| f.name.to_string() == o.item &&
            f.body.as_ref().is_some_and(|b| is_return(b, site))) => Provenance::BodyExit,
        (_, Some(_)) => Provenance::Body,
        (_, None) => Provenance::Declaration,
    }
}
