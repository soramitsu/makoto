//! Carriers of declarations in the checked package, using the same field
//! names, constructors and scalar carriers as the definition emitter.
use crate::names::{shape, R};
use crate::render::{carrier, field_name, is_bool, tag_helper, variant_term};
use crate::term::{Carrier, Term};
use makoto_core::{Program, Ty, TypeDef, TypeId};
use std::collections::BTreeMap;

#[derive(Default, Clone, Debug)]
pub struct Datatypes {
    records: BTreeMap<Carrier, Vec<(String, Carrier)>>,
    enums: BTreeMap<Carrier, Vec<String>>,
    /// [0.2] The number of variants of each enum with payloads, by its tag helper.
    tags: BTreeMap<&'static str, usize>,
    signatures: BTreeMap<String, BTreeMap<String, (Vec<Carrier>, Carrier)>>,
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
                    out.records
                        .insert(carrier(p, &Ty::Struct(id), s.span)?, fields);
                }
                // [0.2] An enum with payloads has no fieldless constructor values: it is not
                // offered for case splits over constructors (`variants` answers `None`).
                TypeDef::Enum(e) if e.has_payloads() => {
                    out.tags.insert(tag_helper(p, id, e.span)?, e.variants.len());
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
    pub fn variants(&self, c: &Carrier) -> Option<&[String]> {
        self.enums.get(c).map(Vec::as_slice)
    }
    /// [0.2] The variant count of the enum whose tag helper (A1 §11.2) is `helper`: its
    /// definition is a `match` returning the constructor index, so every tag value lies in
    /// `0 ≤ tag < variants`.
    pub fn tag_variants(&self, helper: &str) -> Option<usize> {
        self.tags.get(helper).copied()
    }
    pub fn signature(&self, m: &str, f: &str) -> Option<(&[Carrier], &Carrier)> {
        self.signatures
            .get(m)?
            .get(f)
            .map(|(args, result)| (args.as_slice(), result))
    }
}
