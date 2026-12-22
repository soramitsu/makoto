//! Types (ch. 01 §3): resolution of surface types to Core [`Ty`], transparent aliases,
//! refinement aliases, struct and enum definitions, type formation per position, Copy, and the
//! erased scalar base.

use crate::codes;
use crate::env::{Ctx, Def, Env, FieldInfo, Lazy, Resolved, SynthType, TypeSrc, VariantInfo, VariantShape};
use makoto_base::{Diagnostic, Span};
use makoto_core::{IntTy, Ty, TypeId};
use makoto_syntax::ast::{self, BinaryOp, IntSuffix, IntType, TypeKind};
use num_bigint::{BigInt, Sign};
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
        // [0.2] A 0.1 package refuses them at load with E0218
        // (`makoto_syntax::profile::constructs_beyond_0_1`).
        IntType::U128 => IntTy::U128,
        IntType::I128 => IntTy::I128,
    }
}

pub(crate) fn suffix_ty(s: IntSuffix) -> Ty {
    match s {
        IntSuffix::Machine(i) => Ty::Int(int_ty(i)),
        IntSuffix::BigInt => Ty::BigInt,
        IntSuffix::BigUint => Ty::BigUint,
    }
}

/// Every integer type has the arithmetic, bitwise and shift operators. The wrapping forms
/// reduce modulo a machine width, which `BigInt` and `BigUint` do not have.
pub(crate) fn arithmetic_operand(ty: &Ty, op: BinaryOp) -> bool {
    matches!(ty, Ty::Int(_))
        || (ty.is_big() && !matches!(op, BinaryOp::AddWrap | BinaryOp::SubWrap | BinaryOp::MulWrap | BinaryOp::ShlWrap))
}

/// The diagnostic for a type on which `op` is not defined.
pub(crate) fn operator_note(ty: &Ty, op: BinaryOp) -> &'static str {
    if ty.is_big() && !arithmetic_operand(ty, op) {
        " (a wrapping operator needs a machine width)"
    } else {
        ""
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
    /// Resolve the same literals in constants, executable code and specifications.
    /// An explicit suffix always wins over the contextual integer type.
    pub fn integer_literal(
        &mut self,
        lit: &ast::IntLit,
        negative: bool,
        hint: Option<&Ty>,
        span: Span,
        spec: bool,
    ) -> Result<(Ty, BigInt), ()> {
        let mut value: BigInt = lit.value.parse().map_err(|_| ())?;
        if negative {
            value = -value;
        }
        let ty = lit.suffix.map(suffix_ty).unwrap_or_else(|| match hint.map(|h| self.strip(h)) {
            Some(t @ (Ty::Int(_) | Ty::BigInt | Ty::BigUint)) => t,
            Some(Ty::MathNat) if spec && value.sign() != Sign::Minus => Ty::MathNat,
            _ if spec => Ty::MathInt,
            _ => Ty::Int(IntTy::I32),
        });
        let fits = match ty {
            Ty::Int(t) => t.contains_big(&value),
            Ty::BigUint => value.sign() != Sign::Minus,
            _ => true,
        };
        if !fits {
            self.err(codes::LITERAL_RANGE, span, format!("literal `{}{}` is out of the range of `{}`", if negative { "-" } else { "" }, lit.text, self.ty_str(&ty)));
            return Err(());
        }
        Ok((ty, value))
    }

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
                if let Some(t) = self.type_argument(cx, p) {
                    return t;
                }
                // Like AllocError these are 0.2 prelude names. Source-defined types win.
                if p.prefix.is_none() && matches!(p.name.name.as_str(), "BigInt" | "BigUint")
                    && self.lookup_local_ns(cx.module, &p.name.name).is_none()
                {
                    if !self.v02() {
                        self.err(codes::BAD_TYPE_POSITION, p.span, format!("`{}` requires Makoto 0.2", p.name.name));
                        return Err(());
                    }
                    return Ok(Ty::big(p.name.name == "BigUint"));
                }
                if self.is_alloc_error(cx, p) {
                    return Ok(Ty::Struct(self.synth_id(SynthType::AllocError)));
                }
                let def = self.resolve_item(cx, p)?;
                match def {
                    Def::Type(idx) if matches!(self.types[idx].kind, TypeSrc::Struct(s) if s.generics.is_some()) => {
                        self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, p.span, "a generic record requires its type arguments");
                        Err(())
                    }
                    Def::Type(idx) => self.type_of_def(idx, p.span),
                    other => {
                        self.err(codes::NOT_A_TYPE, p.span, format!("`{}` is not a type", self.def_name(other)));
                        Err(())
                    }
                }
            }
            TypeKind::Tuple(ts) if self.v02() => {
                let mut elems = Vec::new();
                for x in ts {
                    elems.push(self.resolve_type(cx, x)?);
                }
                Ok(self.tuple_ty(elems))
            }
            TypeKind::Instance { path, args } if self.v02() && path.prefix.is_none() && matches!(path.name.name.as_str(), "Map" | "Set") => {
                self.collection_type(cx, &path.name.name, args)
            }
            TypeKind::Instance { path, args } if self.v02() && path.prefix.is_none() && path.name.name == "Result" => {
                let tys: Vec<&ast::Type> = args
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        ast::GenericArg::Type(t) => Some(t),
                        ast::GenericArg::Const(_) => None,
                    })
                    .collect();
                if tys.len() != 2 || args.args.len() != 2 {
                    self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, args.span, format!("`Result` takes 2 type arguments, {} given", args.args.len()));
                    return Err(());
                }
                let ok = self.resolve_type(cx, tys[0])?;
                let err = self.resolve_type(cx, tys[1])?;
                Ok(Ty::Enum(self.synth_id(SynthType::Result(ok, err))))
            }
            TypeKind::Instance { path, args } if self.v02() && path.prefix.is_none() && crate::heap::is_owner(&path.name.name) => {
                let [ast::GenericArg::Type(x)] = args.args.as_slice() else {
                    self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, args.span, format!("`{}` takes one type argument", path.name.name));
                    return Err(());
                };
                let elem = self.resolve_type(cx, x)?;
                let ty = crate::heap::owner_type(&path.name.name, elem).ok_or(())?;
                if let Ty::Atomic(t) = &ty {
                    if self.machine_int(t).is_none() {
                        self.err(codes::NON_INTEGER_ATOMIC, args.span, "the type inside Atomic must be a machine integer or a refinement of one");
                        return Err(());
                    }
                }
                Ok(ty)
            }
            TypeKind::Instance { path, args } if self.v02() => self.record_instance(cx, path, args),
            TypeKind::SelfType if self.v02() => match self.impl_self_ty(cx) {
                Some(t) => Ok(t),
                None => {
                    self.err(codes::UNKNOWN_NAME, t.span, "`Self` is the type of an `impl` block and is not available here");
                    Err(())
                }
            },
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
            (TypeSrc::Alias(_) | TypeSrc::Invariant { .. }, Some(id)) => Ok(Ty::Refined(id)),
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
        let cx = Ctx { record: Some(idx), ..src.ctx() };
        match self.types[idx].kind {
            TypeSrc::Invariant { base, .. } => Ok(Resolved::Base(Ty::Struct(base))),
            TypeSrc::Struct(s) if s.tuple.is_some() => {
                // [0.2] `struct P(A, B);`: a named struct with fields `0`, `1`, … (ch. 01 §8.4).
                let mut fields = Vec::new();
                let mut ok = true;
                for (k, t) in s.tuple.iter().flatten().enumerate() {
                    match self.resolve_type(cx, t) {
                        Ok(ty) if self.check_formation(&ty, Pos::Field, t.span) => {
                            fields.push(FieldInfo { name: k.to_string(), span: t.span, ty, public: src.item.vis.is_pub() })
                        }
                        _ => ok = false,
                    }
                }
                if ok {
                    Ok(Resolved::Fields(fields))
                } else {
                    Err(())
                }
            }
            TypeSrc::Struct(s) => {
                let mut fields = Vec::new();
                let mut seen = BTreeSet::new();
                let mut ok = true;
                for f in &s.fields {
                    if s.invariant.is_some() && f.vis.is_pub() {
                        self.err(codes::PRIVATE_FIELD, f.span, "the fields of an invariant struct must be private to its module");
                        ok = false;
                    }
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
                let mut ok = true;
                for v in &e.variants {
                    if !self.v02() && !matches!(v.fields, ast::VariantFields::Unit) {
                        let (code, msg) = crate::beyond_0_1(makoto_syntax::codes::Unsupported::EnumPayloads);
                        self.err(code, v.span, msg);
                        return Err(());
                    }
                    if !seen.insert(v.name.name.clone()) {
                        self.err(codes::DUPLICATE_MEMBER, v.name.span, format!("duplicate variant `{}`", v.name.name));
                        return Err(());
                    }
                    // [0.2] Payload fields: positional `0`, `1`, … or named; any executable type
                    // except a slice (ch. 01 §8.3). Their visibility is the enum's.
                    let public = src.item.vis.is_pub();
                    let (shape, decls): (VariantShape, Vec<(String, Span, &ast::Type)>) = match &v.fields {
                        ast::VariantFields::Unit => (VariantShape::Unit, Vec::new()),
                        ast::VariantFields::Tuple(ts) => (VariantShape::Tuple, ts.iter().enumerate().map(|(k, t)| (k.to_string(), t.span, t)).collect()),
                        ast::VariantFields::Named(fs) => (VariantShape::Named, fs.iter().map(|f| (f.name.name.clone(), f.span, &f.ty)).collect()),
                    };
                    let mut fields = Vec::new();
                    let mut names = BTreeSet::new();
                    for (name, span, t) in decls {
                        if !names.insert(name.clone()) {
                            self.err(codes::DUPLICATE_MEMBER, span, format!("duplicate field `{name}`"));
                            ok = false;
                            continue;
                        }
                        match self.resolve_type(cx, t) {
                            Ok(ty) if self.check_formation(&ty, Pos::Field, t.span) => fields.push(FieldInfo { name, span, ty, public }),
                            _ => ok = false,
                        }
                    }
                    vs.push(VariantInfo { name: v.name.name.clone(), shape, fields });
                }
                if ok {
                    Ok(Resolved::Variants(vs))
                } else {
                    Err(())
                }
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

    /// The index in `types` of a source-defined type. Panics for a synthetic type id.
    pub fn type_idx(&self, id: TypeId) -> usize {
        self.core_types[id.index()]
    }

    /// The index in `types` of a source-defined type; `None` for a synthetic one.
    pub fn user_type(&self, id: TypeId) -> Option<usize> {
        self.core_types.get(id.index()).copied()
    }

    pub fn type_name(&self, id: TypeId) -> String {
        match self.user_type(id) {
            Some(idx) => {
                let rec = &self.types[idx];
                format!("{}::{}", self.module_name(rec.src.module), rec.name)
            }
            None => self.synth_str(id),
        }
    }

    pub fn is_alloc_error(&self, cx: Ctx, p: &ast::Path) -> bool {
        self.v02() && p.prefix.is_none() && p.name.name == "AllocError"
            && self.lookup_local_ns(cx.module, &p.name.name).is_none()
    }

    /// [0.2] The tuple type of the given elements (`()` for none).
    pub fn tuple_ty(&mut self, elems: Vec<Ty>) -> Ty {
        if elems.is_empty() {
            return Ty::Unit;
        }
        Ty::Struct(self.synth_id(SynthType::Tuple(elems)))
    }

    /// [0.2] The built-in `Result<T, E>` (a synthetic enum until `std` provides it).
    pub fn result_ty(&mut self, ok: Ty, err: Ty) -> Ty {
        Ty::Enum(self.synth_id(SynthType::Result(ok, err)))
    }

    /// [0.2] `(T, E)` if `t` is a `Result` instance.
    pub fn result_parts(&self, t: &Ty) -> Option<(Ty, Ty)> {
        match t {
            Ty::Enum(id) => match self.synth_of(*id) {
                Some(SynthType::Result(a, b)) => Some((a.clone(), b.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// [0.2] Whether `t` is a tuple type.
    pub fn is_tuple(&self, t: &Ty) -> bool {
        matches!(t, Ty::Struct(id) if matches!(self.synth_of(*id), Some(SynthType::Tuple(_))))
    }

    fn synth_str(&self, id: TypeId) -> String {
        match self.synth_of(id) {
            Some(SynthType::Tuple(ts)) => {
                let xs: Vec<String> = ts.iter().map(|t| self.ty_str(t)).collect();
                format!("({})", xs.join(", "))
            }
            Some(SynthType::AllocError) => "AllocError".into(),
            Some(SynthType::Result(a, b)) => format!("Result<{}, {}>", self.ty_str(a), self.ty_str(b)),
            None => format!("<type {}>", id.0),
        }
    }

    /// Fields of a struct (empty if its definition failed).
    pub fn struct_fields(&mut self, id: TypeId) -> Vec<FieldInfo> {
        if let Some(SynthType::Tuple(ts)) = self.synth_of(id) {
            return ts.iter().enumerate().map(|(k, t)| FieldInfo { name: k.to_string(), span: Span::DUMMY, ty: t.clone(), public: true }).collect();
        }
        let Some(idx) = self.user_type(id) else { return Vec::new() };
        match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Fields(f)) => f,
            _ => Vec::new(),
        }
    }

    /// The module of a source-defined struct or enum (`usize::MAX` for a synthetic type,
    /// whose members are all public).
    pub fn struct_module(&self, id: TypeId) -> usize {
        match self.user_type(id) {
            Some(idx) => self.types[idx].src.module,
            None => usize::MAX,
        }
    }

    pub fn enum_variants(&mut self, id: TypeId) -> Vec<String> {
        self.enum_variant_infos(id).into_iter().map(|v| v.name).collect()
    }

    /// [0.2] The variants of an enum with their payload fields (empty if its definition
    /// failed).
    pub fn enum_variant_infos(&mut self, id: TypeId) -> Vec<VariantInfo> {
        if let Some(SynthType::Result(a, b)) = self.synth_of(id) {
            let (a, b) = (a.clone(), b.clone());
            let one = |name: &str, ty: Ty| VariantInfo {
                name: name.into(),
                shape: VariantShape::Tuple,
                fields: vec![FieldInfo { name: "0".into(), span: Span::DUMMY, ty, public: true }],
            };
            return vec![one("Ok", a), one("Err", b)];
        }
        let Some(idx) = self.user_type(id) else { return Vec::new() };
        match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Variants(v)) => v,
            _ => Vec::new(),
        }
    }

    /// [0.2] Core `EnumDef.payloads`: one field-type list per variant, or empty when no
    /// variant has a payload (the 0.1 shape).
    pub fn enum_payloads(&mut self, id: TypeId) -> Vec<Vec<Ty>> {
        let vs = self.enum_variant_infos(id);
        if vs.iter().all(|v| v.fields.is_empty()) {
            return Vec::new();
        }
        vs.into_iter().map(|v| v.fields.into_iter().map(|f| f.ty).collect()).collect()
    }

    /// Whether an enum has a variant with a payload (decided from the source, without
    /// resolving the payload types).
    pub fn enum_has_payloads(&self, id: TypeId) -> bool {
        match self.user_type(id) {
            Some(idx) => match self.types[idx].kind {
                TypeSrc::Enum(e) => e.variants.iter().any(|v| !matches!(v.fields, ast::VariantFields::Unit)),
                _ => false,
            },
            None => matches!(self.synth_of(id), Some(SynthType::Result(..))),
        }
    }

    fn derives_copy(&self, idx: usize) -> bool {
        self.types[idx].src.item.attrs.iter().any(|a| a.name.name == "derive" && a.args.iter().any(|x| x.name == "Copy"))
    }

    /// A struct is Copy when it derives Copy; a tuple when every element is Copy.
    pub fn struct_is_copy(&self, id: TypeId) -> bool {
        match self.user_type(id) {
            Some(idx) => self.derives_copy(idx),
            None => match self.synth_of(id) {
                Some(SynthType::AllocError) => true,
                Some(SynthType::Tuple(ts)) => ts.iter().all(|t| self.is_copy(t)),
                _ => false,
            },
        }
    }

    /// A fieldless enum is Copy (0.1). [0.2] An enum with payloads is Copy when it derives
    /// Copy (its payloads are then checked to be Copy); `Result<T, E>` when `T` and `E` are.
    pub fn enum_is_copy(&self, id: TypeId) -> bool {
        match self.user_type(id) {
            Some(idx) => !self.types[idx].name.starts_with("{fn#") && (!self.enum_has_payloads(id) || self.derives_copy(idx)),
            None => match self.synth_of(id) {
                Some(SynthType::Result(a, b)) => self.is_copy(a) && self.is_copy(b),
                _ => false,
            },
        }
    }

    /// The hidden representation of an invariant struct, if this is its source type.
    pub fn invariant_base(&self, id: TypeId) -> Option<TypeId> {
        match self.types[self.user_type(id)?].kind {
            TypeSrc::Invariant { base, .. } => Some(base),
            _ => None,
        }
    }

    /// The base of a refinement (one level), if resolved.
    pub fn refine_base(&mut self, id: TypeId) -> Option<Ty> {
        let idx = self.user_type(id)?;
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

    /// Scalars: `bool`, executable integers, fieldless enums and refinements of those (a
    /// refinement's base is checked to be a scalar at its definition).
    pub fn is_scalar(&self, t: &Ty) -> bool {
        match t {
            Ty::Refined(id) => self.invariant_base(*id).is_none(),
            Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,
            // [0.2] An enum with payloads is not a scalar.
            Ty::Enum(id) => !self.enum_has_payloads(*id),
            _ => false,
        }
    }

    /// Options own their payload: an executable Copy value in 0.1; [0.2] any executable type
    /// except a slice.
    pub fn is_option_payload(&self, t: &Ty) -> bool {
        if self.v02() {
            return !t.is_spec_only() && !matches!(t, Ty::Slice(_));
        }
        !t.is_spec_only() && self.is_copy(t)
    }

    /// ch. 01 §3.1.
    pub fn is_copy(&self, t: &Ty) -> bool {
        match t {
            Ty::Refined(id) => self.invariant_base(*id).is_none_or(|base| self.struct_is_copy(base)),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,
            Ty::Enum(id) => self.enum_is_copy(*id),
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

    /// Integer-like: an executable integer or refinement, `int` or `nat`.
    pub fn is_int_like(&mut self, t: &Ty) -> bool {
        matches!(self.base(t), Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt)
    }

    /// Render a type for messages.
    pub fn ty_str(&self, t: &Ty) -> String {
        match t {
            Ty::Unit => "()".into(),
            Ty::Bool => "bool".into(),
            Ty::Int(i) => i.name().into(),
            Ty::BigInt => "BigInt".into(),
            Ty::BigUint => "BigUint".into(),
            Ty::Array(e, n) => format!("[{}; {n}]", self.ty_str(e)),
            Ty::Slice(e) => format!("[{}]", self.ty_str(e)),
            Ty::Option(e) => format!("Option<{}>", self.ty_str(e)),
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => match self.user_type(*id) {
                Some(idx) => self.types[idx].name.clone(),
                None => self.synth_str(*id),
            },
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
        // [0.2] Fields and payloads may have any executable type except a slice (ch. 01 §8.3).
        if pos == Pos::Field && !self.v02() && !(self.is_scalar(t) || matches!(t, Ty::Array(..) | Ty::Struct(_))) {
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
            Ty::Int(i) if i.is_wide() && !self.v02() => Err(format!("`{}`: not supported in 0.1", i.name())),
            Ty::BigInt | Ty::BigUint if !self.v02() => Err(format!("`{}`: not supported in 0.1", self.ty_str(t))),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::Struct(_) | Ty::Enum(_) | Ty::Refined(_) => Ok(()),
            Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e) | Ty::Mutex(e) | Ty::Atomic(e) | Ty::Task(e) if self.v02() => self.formation(e, false),
            Ty::MathMap(k, v) if self.v02() && spec_ok => {
                self.formation(k, true)?;
                self.formation(v, true)
            }
            Ty::MathSet(t) if self.v02() && spec_ok => self.formation(t, true),
            Ty::MathMap(..) | Ty::MathSet(_) if self.v02() => {
                Err(format!("the specification-only type `{}` cannot be used in executable code", self.ty_str(t)))
            }
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) | Ty::MathMap(..) | Ty::MathSet(_) => {
                Err(format!("`{}`: not supported in 0.1", self.ty_str(t)))
            }
            Ty::Array(e, _) => {
                self.formation(e, spec_ok)?;
                // [0.2] Array elements may have any executable type except a slice.
                if self.v02() {
                    if matches!(**e, Ty::Slice(_)) {
                        return Err("array elements cannot be slices".into());
                    }
                    return Ok(());
                }
                if !self.is_scalar(e) {
                    return Err(format!("array elements must be scalars, not `{}`", self.ty_str(e)));
                }
                Ok(())
            }
            // Map::get returns Option<V> even when V is a specification value.
            Ty::Option(e) if self.v02() && spec_ok => self.formation(e, true),
            Ty::Option(e) => {
                self.formation(e, false)?;
                if !self.is_option_payload(e) {
                    let what = if self.v02() { "an executable type" } else { "an executable Copy type" };
                    return Err(format!("the payload of `Option` must be {what}, not `{}`", self.ty_str(e)));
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

    /// The struct and enum types a value of type `t` contains by value: itself if nominal,
    /// else through arrays, `Option`s, tuples and `Result`s. [0.2] Recursion through `Box`
    /// and `Vec` would be allowed; nothing here looks through them.
    fn contained_nominals(&mut self, t: &Ty, out: &mut Vec<TypeId>) {
        match t {
            Ty::Refined(id) => out.extend(self.invariant_base(*id)),
            Ty::Struct(id) | Ty::Enum(id) if self.user_type(*id).is_some() => out.push(*id),
            Ty::Struct(id) | Ty::Enum(id) => match self.synth_of(*id).cloned() {
                Some(SynthType::Tuple(ts)) => ts.iter().for_each(|x| self.contained_nominals(x, out)),
                Some(SynthType::Result(a, b)) => {
                    self.contained_nominals(&a, out);
                    self.contained_nominals(&b, out);
                }
                None | Some(SynthType::AllocError) => {}
            },
            Ty::Array(e, _) | Ty::Option(e) => self.contained_nominals(e, out),
            _ => {}
        }
    }

    /// The component types of a source-defined struct (its fields) or enum (its payloads).
    fn components(&mut self, id: TypeId) -> Vec<Ty> {
        match self.user_type(id).map(|idx| self.types[idx].kind) {
            Some(TypeSrc::Struct(_)) => self.struct_fields(id).into_iter().map(|f| f.ty).collect(),
            Some(TypeSrc::Enum(_)) => self.enum_variant_infos(id).into_iter().flat_map(|v| v.fields.into_iter().map(|f| f.ty)).collect(),
            _ => Vec::new(),
        }
    }

    /// Check every struct (and, in 0.2, every enum with payloads) for by-value recursion
    /// (after all definitions are resolved).
    pub fn check_struct_recursion(&mut self) {
        for idx in 0..self.types.len() {
            let Some(id) = self.types[idx].core else { continue };
            let is_enum = matches!(self.types[idx].kind, TypeSrc::Enum(_));
            if !matches!(self.types[idx].kind, TypeSrc::Struct(_)) && !(is_enum && self.enum_has_payloads(id)) {
                continue;
            }
            let mut stack = vec![id];
            let mut seen = BTreeSet::new();
            let mut cyclic = false;
            while let Some(cur) = stack.pop() {
                let mut next = Vec::new();
                for t in self.components(cur) {
                    self.contained_nominals(&t, &mut next);
                }
                for n in next {
                    if n == id {
                        cyclic = true;
                    } else if seen.insert(n) {
                        stack.push(n);
                    }
                }
            }
            if cyclic {
                let span = self.types[idx].src.item.span;
                let name = self.types[idx].name.clone();
                if self.v02() {
                    let what = if is_enum { "enum" } else { "struct" };
                    self.err(codes::UNBOXED_RECURSIVE_TYPE, span, format!("{what} `{name}` contains itself by value (recursion must go through `Box` or `Vec`)"));
                } else {
                    self.err(codes::TYPE_CYCLE, span, format!("struct `{name}` contains itself by value"));
                }
            }
        }
    }

    /// Structural equality would observe each field of a value. A cell or
    /// task has no specification value, including inside owners (02 §11.1).
    /// Functions may still project unrelated fields and match option tags.
    pub fn contains_handle(&mut self, ty: &Ty) -> bool {
        if matches!(ty, Ty::Unit | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::Bool | Ty::MathInt | Ty::MathNat) {
            return false;
        }
        let mut seen = BTreeSet::new();
        let mut todo = vec![ty.clone()];
        while let Some(t) = todo.pop() {
            match t {
                Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => return true,
                Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) | Ty::Option(e) | Ty::Vec(e)
                | Ty::Shared(e) | Ty::Box(e) | Ty::MathSet(e) => todo.push(*e),
                Ty::MathMap(k, v) => todo.extend([*k, *v]),
                Ty::Struct(id) if seen.insert(id) => todo.extend(self.struct_fields(id).into_iter().map(|f| f.ty)),
                Ty::Enum(id) if seen.insert(id) => todo.extend(self.enum_payloads(id).into_iter().flatten()),
                Ty::Refined(id) if seen.insert(id) => todo.push(self.strip(&Ty::Refined(id))),
                _ => {}
            }
        }
        false
    }

    /// Verify structural eligibility before lowering derived bodies.
    pub fn check_derive_copy(&mut self) {
        for idx in 0..self.types.len() {
            let Some(id) = self.types[idx].core else { continue };
            if self.types[idx].src.item.attrs.iter().any(|a| a.name.name == "derive" && a.args.iter().any(|arg| arg.name == "Eq"))
                && !self.types[idx].hidden_fields()
            {
                if let Ok(ty) = self.type_of_def(idx, self.types[idx].src.item.span) {
                    if self.contains_handle(&ty) {
                        self.err(codes::BAD_OPERANDS, self.types[idx].src.item.span, "cannot derive Eq for a type containing Mutex, Atomic or Task");
                    }
                }
            }
            if matches!(self.types[idx].kind, TypeSrc::Enum(_)) && self.enum_has_payloads(id) && self.derives_copy(idx) {
                // [0.2] An enum deriving Copy needs Copy payloads (ch. 01 §8.3).
                for v in self.enum_variant_infos(id) {
                    for f in v.fields {
                        if !self.is_copy(&f.ty) {
                            let name = self.types[idx].name.clone();
                            let ts = self.ty_str(&f.ty);
                            self.err(codes::BAD_DERIVE_COPY, f.span, format!("enum `{name}` derives Copy, but variant `{}` has a payload of the non-Copy type `{ts}`", v.name));
                        }
                    }
                }
                continue;
            }
            if !matches!(self.types[idx].kind, TypeSrc::Struct(_)) || !self.struct_is_copy(id) {
                continue;
            }
            if self.types[idx].src.item.attrs.iter().any(|a| a.name.name == "linear") {
                self.err(codes::BAD_DERIVE_COPY, self.types[idx].src.item.span, "a linear struct cannot derive Copy");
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
