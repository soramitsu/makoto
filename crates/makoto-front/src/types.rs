//! Types (ch. 01 §3): resolution of surface types to Core [`Ty`], transparent aliases,
//! refinement aliases, struct and enum definitions, type formation per position, Copy, and the
//! erased scalar base.

use crate::codes;
use crate::env::{Ctx, Def, Env, FieldInfo, Lazy, Resolved, TypeSrc};
use makoto_base::{Diagnostic, Span};
use makoto_core::{IntTy, Ty, TypeId};
use makoto_syntax::ast::{self, IntType, TypeKind};
use std::collections::BTreeSet;

pub(crate) fn int_ty(t: IntType) -> IntTy {
    match t {
        IntType::I8 => IntTy::I8,
        IntType::I16 => IntTy::I16,
        IntType::I32 => IntTy::I32,
        IntType::I64 => IntTy::I64,
        IntType::U8 => IntTy::U8,
        IntType::U16 => IntTy::U16,
        IntType::U32 => IntTy::U32,
        IntType::U64 => IntTy::U64,
        IntType::Usize => IntTy::Usize,
        // Refused at load with E0218 (`makoto_syntax::profile::constructs_beyond_0_1`), so no
        // checked tree contains them.
        IntType::U128 | IntType::I128 => unreachable!("128-bit integers are refused before resolution"),
    }
}

/// Where a type occurs, for the formation rules of ch. 01 §3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pos {
    /// An executable local, value parameter, result, constant: no specification-only types.
    Exec,
    /// A struct field: a scalar, an array of scalars or a struct.
    Field,
    /// A specification position: ghost locals and parameters, spec functions, lemmas, binders.
    Spec,
}

impl<'a> Env<'a> {
    /// Resolve a surface type. Reference types are handled by parameter resolution only; here
    /// they are an error (the parser already rejects them elsewhere).
    pub fn resolve_type(&mut self, cx: Ctx, t: &ast::Type) -> Result<Ty, ()> {
        match &t.kind {
            TypeKind::Bool => Ok(Ty::Bool),
            TypeKind::Int(i) => Ok(Ty::Int(int_ty(*i))),
            TypeKind::Unit => Ok(Ty::Unit),
            TypeKind::MathInt => Ok(Ty::MathInt),
            TypeKind::Nat => Ok(Ty::MathNat),
            TypeKind::Seq(e) => Ok(Ty::Seq(Box::new(self.resolve_type(cx, e)?))),
            TypeKind::Option(e) => Ok(Ty::Option(Box::new(self.resolve_type(cx, e)?))),
            TypeKind::Array { elem, len } => {
                let e = self.resolve_type(cx, elem)?;
                let n = self.eval_array_len(cx, len)?;
                Ok(Ty::Array(Box::new(e), n))
            }
            TypeKind::Ref { .. } | TypeKind::SliceRef { .. } => {
                self.err(codes::BAD_TYPE_POSITION, t.span, "a reference type may only be the type of an executable function parameter");
                Err(())
            }
            TypeKind::Path(p) => {
                let def = self.resolve_item(cx, p)?;
                match def {
                    Def::Type(idx) => self.type_of_def(idx, p.span),
                    other => {
                        self.err(codes::NOT_A_TYPE, p.span, format!("`{}` is not a type", self.def_name(other)));
                        Err(())
                    }
                }
            }
            TypeKind::Tuple(_) | TypeKind::Instance { .. } | TypeKind::Fn(_) | TypeKind::SelfType | TypeKind::Str => {
                use makoto_syntax::codes::Unsupported as U;
                let u = match &t.kind {
                    TypeKind::Tuple(_) => U::Tuples,
                    TypeKind::Instance { path, .. } => match path.name.name.as_str() {
                        "Result" => U::ResultType,
                        "Box" | "Vec" | "String" => U::HeapAllocation,
                        _ => U::Generics,
                    },
                    TypeKind::Fn(_) => U::Closures,
                    TypeKind::SelfType => U::Methods,
                    _ => U::StringValues,
                };
                let (code, msg) = crate::beyond_0_1(u);
                self.err(code, t.span, msg);
                Err(())
            }
        }
    }

    /// The type denoted by a type item: a struct, an enum, a refinement, or the target of a
    /// transparent alias.
    pub fn type_of_def(&mut self, idx: usize, span: Span) -> Result<Ty, ()> {
        match (self.types[idx].kind, self.types[idx].core) {
            (TypeSrc::Struct(_), Some(id)) => Ok(Ty::Struct(id)),
            (TypeSrc::Enum(_), Some(id)) => Ok(Ty::Enum(id)),
            (TypeSrc::Alias(_), Some(id)) => Ok(Ty::Refined(id)),
            (TypeSrc::Alias(_), None) => match self.force_type(idx, span)? {
                Resolved::Alias(t) => Ok(t),
                _ => Err(()),
            },
            _ => Err(()),
        }
    }

    /// Resolve the definition of a type item (struct fields, enum variants, alias target,
    /// refinement base), once.
    pub fn force_type(&mut self, idx: usize, use_span: Span) -> Result<Resolved, ()> {
        match &self.types[idx].resolved {
            Lazy::Done(r) => return Ok(r.clone()),
            Lazy::Failed => return Err(()),
            Lazy::Busy => {
                let name = self.types[idx].name.clone();
                let def_span = self.types[idx].src.item.span;
                self.push_diag(
                    Diagnostic::error(codes::TYPE_CYCLE, use_span, format!("the definition of type `{name}` depends on itself"))
                        .with_label(def_span, "defined here"),
                );
                if self.quiet == 0 {
                    self.types[idx].resolved = Lazy::Failed;
                }
                return Err(());
            }
            Lazy::Todo => {}
        }
        self.types[idx].resolved = Lazy::Busy;
        let r = self.resolve_type_def(idx);
        if matches!(self.types[idx].resolved, Lazy::Failed) {
            return Err(());
        }
        self.types[idx].resolved = match &r {
            Ok(v) => Lazy::Done(v.clone()),
            // A failure while diagnostics are suppressed is not memoized: it is computed again,
            // and reported, outside the probe.
            Err(()) if self.quiet > 0 => Lazy::Todo,
            Err(()) => Lazy::Failed,
        };
        r
    }

    fn resolve_type_def(&mut self, idx: usize) -> Result<Resolved, ()> {
        let src = self.types[idx].src;
        let cx = src.ctx();
        match self.types[idx].kind {
            TypeSrc::Struct(s) => {
                let mut fields = Vec::new();
                let mut seen = BTreeSet::new();
                let mut ok = true;
                for f in &s.fields {
                    if !seen.insert(f.name.name.clone()) {
                        self.err(codes::DUPLICATE_MEMBER, f.name.span, format!("duplicate field `{}`", f.name.name));
                        ok = false;
                        continue;
                    }
                    match self.resolve_type(cx, &f.ty) {
                        Ok(t) => {
                            if self.check_formation(&t, Pos::Field, f.ty.span) {
                                fields.push(FieldInfo { name: f.name.name.clone(), span: f.span, ty: t, public: f.vis.is_pub() });
                            } else {
                                ok = false;
                            }
                        }
                        Err(()) => ok = false,
                    }
                }
                if ok {
                    Ok(Resolved::Fields(fields))
                } else {
                    Err(())
                }
            }
            TypeSrc::Enum(e) => {
                let mut seen = BTreeSet::new();
                let mut vs = Vec::new();
                for v in &e.variants {
                    if !matches!(v.fields, ast::VariantFields::Unit) {
                        let (code, msg) = crate::beyond_0_1(makoto_syntax::codes::Unsupported::EnumPayloads);
                        self.err(code, v.span, msg);
                        return Err(());
                    }
                    if !seen.insert(v.name.name.clone()) {
                        self.err(codes::DUPLICATE_MEMBER, v.name.span, format!("duplicate variant `{}`", v.name.name));
                        return Err(());
                    }
                    vs.push(v.name.name.clone());
                }
                Ok(Resolved::Variants(vs))
            }
            TypeSrc::Alias(a) => {
                let t = self.resolve_type(cx, &a.ty)?;
                if a.refinement.is_some() {
                    if !self.is_scalar(&t) {
                        self.err(
                            codes::BAD_TYPE_POSITION,
                            a.ty.span,
                            format!("the base of a refinement must be a scalar (bool, a machine integer, an enum or a refinement of one) in 0.1, not `{}`", self.ty_str(&t)),
                        );
                        return Err(());
                    }
                    Ok(Resolved::Base(t))
                } else {
                    if !self.check_formation(&t, Pos::Spec, a.ty.span) {
                        return Err(());
                    }
                    Ok(Resolved::Alias(t))
                }
            }
        }
    }

    pub fn type_idx(&self, id: TypeId) -> usize {
        self.core_types[id.index()]
    }

    pub fn type_name(&self, id: TypeId) -> String {
        let rec = &self.types[self.type_idx(id)];
        format!("{}::{}", self.module_name(rec.src.module), rec.name)
    }

    /// Fields of a struct (empty if its definition failed).
    pub fn struct_fields(&mut self, id: TypeId) -> Vec<FieldInfo> {
        let idx = self.type_idx(id);
        match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Fields(f)) => f,
            _ => Vec::new(),
        }
    }

    pub fn struct_module(&self, id: TypeId) -> usize {
        self.types[self.type_idx(id)].src.module
    }

    pub fn enum_variants(&mut self, id: TypeId) -> Vec<String> {
        let idx = self.type_idx(id);
        match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Variants(v)) => v,
            _ => Vec::new(),
        }
    }

    pub fn struct_is_copy(&self, id: TypeId) -> bool {
        let rec = &self.types[self.type_idx(id)];
        rec.src.item.attrs.iter().any(|a| a.name.name == "derive" && a.args.iter().any(|x| x.name == "Copy"))
    }

    /// The base of a refinement (one level), if resolved.
    pub fn refine_base(&mut self, id: TypeId) -> Option<Ty> {
        let idx = self.type_idx(id);
        match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Base(t)) => Some(t),
            _ => None,
        }
    }

    /// Named refinements removed recursively (`nat` is kept).
    pub fn strip(&mut self, t: &Ty) -> Ty {
        let mut cur = t.clone();
        for _ in 0..=self.types.len() {
            match cur {
                Ty::Refined(id) => match self.refine_base(id) {
                    Some(b) => cur = b,
                    None => return Ty::Bool,
                },
                _ => return cur,
            }
        }
        cur
    }

    /// The erased scalar base: refinements removed and `nat` mapped to `int`.
    pub fn base(&mut self, t: &Ty) -> Ty {
        match self.strip(t) {
            Ty::MathNat => Ty::MathInt,
            other => other,
        }
    }

    /// The chain of refinements from `t` down to its unrefined base, outermost first:
    /// `[t, base(t), …]` ending in the unrefined type.
    pub fn refinement_chain(&mut self, t: &Ty) -> Vec<Ty> {
        let mut out = vec![t.clone()];
        let mut cur = t.clone();
        for _ in 0..=self.types.len() {
            match cur {
                Ty::Refined(id) => match self.refine_base(id) {
                    Some(b) => {
                        out.push(b.clone());
                        cur = b;
                    }
                    None => break,
                },
                _ => break,
            }
        }
        out
    }

    /// Scalars: `bool`, machine integers, fieldless enums and refinements of those (a
    /// refinement's base is checked to be a scalar at its definition).
    pub fn is_scalar(&self, t: &Ty) -> bool {
        matches!(t, Ty::Bool | Ty::Int(_) | Ty::Enum(_) | Ty::Refined(_))
    }

    /// Options own their payload, which must be an executable Copy value.
    pub fn is_option_payload(&self, t: &Ty) -> bool {
        !t.is_spec_only() && self.is_copy(t)
    }

    /// ch. 01 §3.1.
    pub fn is_copy(&self, t: &Ty) -> bool {
        match t {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Enum(_) | Ty::Refined(_) => true,
            Ty::Array(e, _) | Ty::Option(e) => self.is_copy(e),
            Ty::Struct(id) => self.struct_is_copy(*id),
            Ty::Slice(_) => false,
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) => true,
            // [0.2] Never formed by the 0.1 front end (`formation` refuses them).
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => false,
            Ty::MathMap(..) | Ty::MathSet(_) => true,
        }
    }

    /// The machine integer type underneath refinements, if any.
    pub fn machine_int(&mut self, t: &Ty) -> Option<IntTy> {
        match self.strip(t) {
            Ty::Int(i) => Some(i),
            _ => None,
        }
    }

    /// Integer-like: a machine integer, `int`, `nat`, or a refinement of a machine integer.
    pub fn is_int_like(&mut self, t: &Ty) -> bool {
        matches!(self.base(t), Ty::Int(_) | Ty::MathInt)
    }

    /// Render a type for messages.
    pub fn ty_str(&self, t: &Ty) -> String {
        match t {
            Ty::Unit => "()".into(),
            Ty::Bool => "bool".into(),
            Ty::Int(i) => i.name().into(),
            Ty::Array(e, n) => format!("[{}; {n}]", self.ty_str(e)),
            Ty::Slice(e) => format!("[{}]", self.ty_str(e)),
            Ty::Option(e) => format!("Option<{}>", self.ty_str(e)),
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => self.types[self.type_idx(*id)].name.clone(),
            Ty::MathInt => "int".into(),
            Ty::MathNat => "nat".into(),
            Ty::Seq(e) => format!("Seq<{}>", self.ty_str(e)),
            Ty::Box(e) => format!("Box<{}>", self.ty_str(e)),
            Ty::Vec(e) => format!("Vec<{}>", self.ty_str(e)),
            Ty::Shared(e) => format!("Shared<{}>", self.ty_str(e)),
            Ty::Mutex(e) => format!("Mutex<{}>", self.ty_str(e)),
            Ty::Atomic(e) => format!("Atomic<{}>", self.ty_str(e)),
            Ty::Task(e) => format!("Task<{}>", self.ty_str(e)),
            Ty::MathMap(k, v) => format!("Map<{}, {}>", self.ty_str(k), self.ty_str(v)),
            Ty::MathSet(e) => format!("Set<{}>", self.ty_str(e)),
        }
    }

    /// Check the formation rules of ch. 01 §3 for a type at a position; reports and returns
    /// `false` on a violation.
    pub fn check_formation(&mut self, t: &Ty, pos: Pos, span: Span) -> bool {
        if let Err(msg) = self.formation(t, pos == Pos::Spec) {
            self.err(codes::BAD_TYPE_POSITION, span, msg);
            return false;
        }
        if pos == Pos::Field && !(self.is_scalar(t) || matches!(t, Ty::Array(..) | Ty::Struct(_))) {
            self.err(
                codes::BAD_TYPE_POSITION,
                span,
                format!("`{}` is not a field type (fields are scalars, arrays of scalars and structs)", self.ty_str(t)),
            );
            return false;
        }
        true
    }

    fn formation(&mut self, t: &Ty, spec_ok: bool) -> Result<(), String> {
        match t {
            Ty::Int(i) if i.is_wide() => Err(format!("`{}`: not supported in 0.1", i.name())),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Struct(_) | Ty::Enum(_) | Ty::Refined(_) => Ok(()),
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) | Ty::MathMap(..) | Ty::MathSet(_) => {
                Err(format!("`{}`: not supported in 0.1", self.ty_str(t)))
            }
            Ty::Array(e, _) => {
                self.formation(e, spec_ok)?;
                if !self.is_scalar(e) {
                    return Err(format!("array elements must be scalars, not `{}`", self.ty_str(e)));
                }
                Ok(())
            }
            Ty::Option(e) => {
                self.formation(e, false)?;
                if !self.is_option_payload(e) {
                    return Err(format!("the payload of `Option` must be an executable Copy type, not `{}`", self.ty_str(e)));
                }
                Ok(())
            }
            Ty::Slice(_) => Err("a slice occurs only behind a reference parameter".into()),
            Ty::MathInt | Ty::MathNat => {
                if spec_ok {
                    Ok(())
                } else {
                    Err(format!("the specification-only type `{}` cannot be used in executable code", self.ty_str(t)))
                }
            }
            Ty::Seq(e) => {
                if !spec_ok {
                    return Err(format!("the specification-only type `{}` cannot be used in executable code", self.ty_str(t)));
                }
                self.formation(e, true)
            }
        }
    }

    /// Check every struct for by-value recursion (after all definitions are resolved).
    pub fn check_struct_recursion(&mut self) {
        for idx in 0..self.types.len() {
            let Some(id) = self.types[idx].core else { continue };
            if !matches!(self.types[idx].kind, TypeSrc::Struct(_)) {
                continue;
            }
            let mut stack = vec![id];
            let mut seen = BTreeSet::new();
            let mut cyclic = false;
            while let Some(cur) = stack.pop() {
                for f in self.struct_fields(cur) {
                    if let Ty::Struct(next) = f.ty {
                        if next == id {
                            cyclic = true;
                        } else if seen.insert(next) {
                            stack.push(next);
                        }
                    }
                }
            }
            if cyclic {
                let span = self.types[idx].src.item.span;
                let name = self.types[idx].name.clone();
                self.err(codes::TYPE_CYCLE, span, format!("struct `{name}` contains itself by value"));
            }
        }
    }

    /// `#[derive(Copy)]` eligibility.
    pub fn check_derive_copy(&mut self) {
        for idx in 0..self.types.len() {
            let Some(id) = self.types[idx].core else { continue };
            if !matches!(self.types[idx].kind, TypeSrc::Struct(_)) || !self.struct_is_copy(id) {
                continue;
            }
            for f in self.struct_fields(id) {
                if !self.is_copy(&f.ty) {
                    let name = self.types[idx].name.clone();
                    let ts = self.ty_str(&f.ty);
                    self.err(
                        codes::BAD_DERIVE_COPY,
                        f.span,
                        format!("struct `{name}` derives Copy, but field `{}` has the non-Copy type `{ts}`", f.name),
                    );
                }
            }
        }
    }
}
