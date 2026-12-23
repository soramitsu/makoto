//! Value correspondence between the disjoint nominal types in the comparison base.

use crate::names::{shape, R};
use crate::render::{carrier, enum_def, field_name, refine_def, struct_def, variant_pat, variant_term};
use crate::term::{app1, Bv, Pat, Term};
use makoto_base::Span;
use makoto_core::{Program, Ty, TypeId};
use std::collections::BTreeMap;

pub(super) struct Transport<'p> {
    pub p: &'p Program,
    pub names: &'p BTreeMap<String, (String, String)>,
}

impl Transport<'_> {
    fn same_name(&self, a: TypeId, b: TypeId) -> bool {
        let (a, b) = (self.p.ty(a).name(), self.p.ty(b).name());
        a.name == b.name && self.names.get(&a.module).is_some_and(|id| Some(id) == self.names.get(&b.module))
    }

    /// Check the entire named layout, including hidden fields, before using a common value.
    pub fn check(&self, a: &Ty, b: &Ty) -> R<()> {
        let span = Span::DUMMY;
        match (a, b) {
            (Ty::Refined(x), Ty::Refined(y)) if self.same_name(*x, *y) => {
                self.check(&refine_def(self.p, *x, span)?.base, &refine_def(self.p, *y, span)?.base)
            }
            (Ty::Option(x), Ty::Option(y)) | (Ty::Seq(x), Ty::Seq(y))
            | (Ty::Slice(x), Ty::Slice(y)) => self.check(x, y),
            (Ty::Array(x, m), Ty::Array(y, n)) if m == n => self.check(x, y),
            (Ty::Struct(x), Ty::Struct(y)) if self.same_name(*x, *y) => {
                let (x, y) = (struct_def(self.p, *x, span)?, struct_def(self.p, *y, span)?);
                if x.fields.len() != y.fields.len() { return Err(shape(span, "different struct layouts")); }
                for f in &x.fields {
                    let g = y.fields.iter().find(|g| f.name == g.name)
                        .ok_or_else(|| shape(span, format!("missing corresponding field `{}`", f.name)))?;
                    self.check(&f.ty, &g.ty)?;
                }
                Ok(())
            }
            (Ty::Enum(x), Ty::Enum(y)) if self.same_name(*x, *y) => {
                let (x, y) = (enum_def(self.p, *x, span)?, enum_def(self.p, *y, span)?);
                if x.has_payloads() || y.has_payloads() {
                    Err(shape(span, "enum payload correspondence is not established"))
                } else if x.variants.len() == y.variants.len() && x.variants.iter().all(|v| y.variants.contains(v)) {
                    Ok(())
                } else {
                    Err(shape(span, "different enum layouts"))
                }
            }
            (Ty::Unit, Ty::Unit) | (Ty::Bool, Ty::Bool) | (Ty::MathNat, Ty::MathNat)
            | (Ty::MathInt, Ty::MathInt) | (Ty::BigInt, Ty::BigInt) | (Ty::BigUint, Ty::BigUint) => Ok(()),
            (Ty::Int(x), Ty::Int(y)) if x == y => Ok(()),
            _ => Err(shape(span, "source types have no established cross-version correspondence")),
        }
    }

    pub fn value(&self, from: &Ty, to: &Ty, value: Term) -> R<Term> {
        self.check(from, to)?;
        self.convert(from, to, value)
    }

    fn convert(&self, from: &Ty, to: &Ty, value: Term) -> R<Term> {
        let span = Span::DUMMY;
        let p = self.p;
        let to_carrier = carrier(p, to, span)?;
        if carrier(p, from, span)? == to_carrier { return Ok(value); }
        match (from, to) {
            (Ty::Refined(x), Ty::Refined(y)) => {
                self.convert(&refine_def(p, *x, span)?.base, &refine_def(p, *y, span)?.base, value)
            }
            (Ty::Struct(x), Ty::Struct(y)) => {
                let (xdef, ydef) = (struct_def(p, *x, span)?, struct_def(p, *y, span)?);
                let mut fields = Vec::new();
                for yf in &ydef.fields {
                    let i = xdef.fields.iter().position(|f| f.name == yf.name)
                        .ok_or_else(|| shape(span, "missing corresponding field"))?;
                    let (name, xty) = field_name(p, *x, i as u32, span)?;
                    let projected = Term::Proj(Box::new(value.clone()), name.clone());
                    fields.push((name, self.convert(&xty, &yf.ty, projected)?));
                }
                Ok(Term::StructLit(to_carrier, fields))
            }
            (Ty::Enum(x), Ty::Enum(y)) => {
                let (xdef, ydef) = (enum_def(p, *x, span)?, enum_def(p, *y, span)?);
                let mut arms = Vec::new();
                for (i, v) in xdef.variants.iter().enumerate() {
                    let j = ydef.variants.iter().position(|w| w == v)
                        .ok_or_else(|| shape(span, "missing corresponding variant"))?;
                    arms.push((variant_pat(p, *x, i as u32, span)?, variant_term(p, *y, j as u32, span)?));
                }
                Ok(Term::Match(Box::new(value), arms))
            }
            (Ty::Option(x), Ty::Option(y)) => {
                let b = Bv::new("payload");
                let some = app1("some", self.convert(x, y, b.var())?);
                let none = Term::NoneLit(carrier(p, y, span)?);
                Ok(Term::Match(Box::new(value), vec![(Pat::None, none), (Pat::Some(Some(b)), some)]))
            }
            // A list of side-qualified nominal elements needs a definition of list transport.
            // No such function is present in the approved native vocabulary.
            _ => Err(shape(span, "native profile cannot transport this aggregate carrier")),
        }
    }
}
