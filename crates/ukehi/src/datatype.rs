//! Carriers of declarations in the checked package, using the same field
//! names, constructors and scalar carriers as the definition emitter.
use crate::names::{shape, R};
use crate::render::{carrier, field_helper, field_name, is_bool, tag_helper, variant_term};
use crate::term::{Bid, Bv, Carrier, Term};
use makoto_core::{Program, Ty, TypeDef, TypeId};
use std::collections::BTreeMap;

#[derive(Default, Clone, Debug)]
pub struct Datatypes {
    records: BTreeMap<Carrier, Vec<(String, Carrier)>>,
    enums: BTreeMap<Carrier, Vec<String>>,
    /// [0.2] The number of variants of each enum with payloads, by its tag helper.
    tags: BTreeMap<&'static str, usize>,
    /// The exact emitted carrier, helper, constructor heads and arities in declaration order.
    tagged: BTreeMap<Carrier, TaggedEnum>,
    recursive_guards: BTreeMap<&'static str, (Bid, Carrier, Term)>,
    signatures: BTreeMap<String, BTreeMap<String, (Vec<Carrier>, Carrier)>>,
}

#[derive(Clone, Debug)]
struct TaggedEnum {
    helper: &'static str,
    constructors: Vec<(Term, usize)>,
    fields: Vec<Vec<&'static str>>,
}

impl Datatypes {
    pub(crate) fn from_program(p: &Program) -> R<Self> {
        let mut out = Self::default();
        for (i, ty) in p.types.iter().enumerate() {
            let id = TypeId(i as u32);
            match ty {
                TypeDef::Struct(s) => {
                    let mut fields = Vec::new();
                    for j in 0..s.fields.len() {
                        let (name, ty) = field_name(p, id, j as u32, s.span)?;
                        fields.push((name, carrier(p, &ty, s.span)?));
                    }
                    let c = carrier(p, &Ty::Struct(id), s.span)?;
                    if let Some(tail) = crate::render::recursive::tail(p, id, s)? {
                        let helper = tail.name;
                        let x = Bv::new("record");
                        let body = crate::render::recursive::struct_wf(p, s, tail, &x.var(), 0, s.span)?;
                        if out.recursive_guards.insert(helper, (x.id, c.clone(), body)).is_some() {
                            return Err(shape(s.span, "duplicate recursive record predicate"));
                        }
                    }
                    out.records.insert(c, fields);
                }
                // [0.2] An enum with payloads has no fieldless constructor values: it is not
                // offered for case splits over constructors (`variants` answers `None`).
                TypeDef::Enum(e) if e.has_payloads() => {
                    let helper = tag_helper(p, id, e.span)?;
                    out.tags.insert(helper, e.variants.len());
                    let mut constructors = Vec::new();
                    let mut fields = Vec::new();
                    for j in 0..e.variants.len() as u32 {
                        constructors.push((variant_term(p, id, j, e.span)?, e.payload(j).len()));
                        fields.push((0..e.payload(j).len() as u32)
                            .map(|k| field_helper(p, id, j, k, e.span))
                            .collect::<R<Vec<_>>>()?);
                    }
                    let ty = carrier(p, &Ty::Enum(id), e.span)?;
                    out.tagged.insert(
                        ty,
                        TaggedEnum {
                            helper,
                            constructors,
                            fields,
                        },
                    );
                }
                TypeDef::Enum(e) => {
                    let mut variants = Vec::new();
                    for j in 0..e.variants.len() {
                        let Term::Ctor { variant, .. } = variant_term(p, id, j as u32, e.span)?
                        else {
                            return Err(shape(e.span, "expected a fieldless enum constructor"));
                        };
                        variants.push(variant);
                    }
                    out.enums
                        .insert(carrier(p, &Ty::Enum(id), e.span)?, variants);
                }
                TypeDef::Refine(_) => {}
            }
        }
        for f in &p.spec_fns {
            let args = f
                .params
                .iter()
                .map(|id| {
                    let var = f
                        .locals
                        .get(id.index())
                        .ok_or_else(|| shape(f.span, "missing spec parameter"))?;
                    carrier(p, &var.ty, f.span)
                })
                .collect::<R<Vec<_>>>()?;
            let result = if is_bool(p, &f.ret) {
                Carrier::Prop
            } else {
                carrier(p, &f.ret, f.span)?
            };
            out.signatures
                .entry(f.name.module.clone())
                .or_default()
                .insert(f.name.name.clone(), (args, result));
        }
        Ok(out)
    }

    pub fn fields(&self, c: &Carrier) -> Option<&[(String, Carrier)]> {
        self.records.get(c).map(Vec::as_slice)
    }

    /// Exact guard for one layer of a generated recursive record helper.
    /// A present link requires both its child's base guard and its refinement.
    pub fn recursive_guard(&self, helper: &str) -> Option<(Bid, &Carrier, &Term)> {
        let (id, ty, body) = self.recursive_guards.get(helper)?;
        Some((*id, ty, body))
    }
    pub fn variants(&self, c: &Carrier) -> Option<&[String]> {
        self.enums.get(c).map(Vec::as_slice)
    }
    /// [0.2] The variant count of the enum whose tag helper (A1 §11.2) is `helper`: its
    /// definition is a `match` returning the constructor index, so every tag value lies in
    /// `0 ≤ tag < variants`.
    pub fn tag_variants(&self, helper: &str) -> Option<usize> {
        self.tags.get(helper).copied()
    }
    /// The generated tag function of this payload enum, if any (A1 §11.2).
    pub fn enum_tag(&self, c: &Carrier) -> Option<&'static str> {
        self.tagged.get(c).map(|e| e.helper)
    }

    /// An exact application of the checked declaration's constructor, with its
    /// declared arity. No constructor index is inferred from a source spelling.
    pub fn constructor_tag(&self, c: &Carrier, value: &Term) -> Option<usize> {
        let (ctor, arity) = match value {
            Term::App(head, args) if !args.is_empty() => (head.as_ref(), args.len()),
            Term::Ctor { .. } => (value, 0),
            _ => return None,
        };
        self.tagged
            .get(c)?
            .constructors
            .iter()
            .position(|(head, n)| head == ctor && *n == arity)
    }

    /// The active projectors in declaration order for an exact constructor
    /// application of this carrier. Reject unknown heads and partial applications.
    pub fn constructor_fields(&self, c: &Carrier, value: &Term) -> Option<&[&'static str]> {
        let index = self.constructor_tag(c, value)?;
        self.tagged.get(c)?.fields.get(index).map(Vec::as_slice)
    }

    /// Reduce the exact declared tag or an active-variant projector on an
    /// explicit constructor (A1 §11.2). Inactive projectors remain opaque.
    pub fn constructor_observation(&self, helper: &str, value: &Term) -> Option<Term> {
        let (head, args) = match value {
            Term::App(head, args) => (head.as_ref(), args.as_slice()),
            t @ Term::Ctor { .. } => (t, &[][..]),
            _ => return None,
        };
        let Term::Ctor { module, ty, .. } = head else { return None };
        let carrier = Carrier::Named { module: module.clone(), name: ty.clone() };
        let k = self.constructor_tag(&carrier, value)?;
        let decl = self.tagged.get(&carrier)?;
        if helper == decl.helper {
            return Some(crate::term::int(k));
        }
        let i = decl.fields.get(k)?.iter().position(|field| *field == helper)?;
        args.get(i).cloned()
    }

    pub fn signature(&self, m: &str, f: &str) -> Option<(&[Carrier], &Carrier)> {
        self.signatures
            .get(m)?
            .get(f)
            .map(|(args, result)| (args.as_slice(), result))
    }
}
