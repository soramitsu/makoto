//! The well-formedness rules of `kotowari/03-core.md` §3, as amended by the doc comments of
//! `makoto-core` (which are authoritative where they differ from the chapter).
//!
//! A failure is an internal compiler error: Core that violates these rules was produced by a
//! faulty front end, never by a faulty user program. Every message therefore names the item,
//! the statement site and a rendering of the offending construct (see [`crate::pretty`]).
//!
//! # Diagnostic codes
//!
//! | Code | Rule |
//! | --- | --- |
//! | `E0900` | program structure: item tables, indices in range, names, spans, files, entry point |
//! | `E0901` | type formation: well-formed types, spec-only types and slices only where allowed, struct and refinement cycles, `derive(Copy)` |
//! | `E0902` | typing of executable operands, rvalues, places and statements |
//! | `E0903` | typing of specification expressions and clauses |
//! | `E0904` | definite initialization and moves |
//! | `E0905` | loans: the argument list of a call (borrowable places, aliasing, `Call.dst`) |
//! | `E0906` | writes: `Assign` targets and `&mut` loans need a writable root |
//! | `E0907` | exits: every path ends in `Return`/`Unreachable`; no statement after one that never completes normally; `Return.value` |
//! | `E0908` | `Switch` and `match`: pattern types, order, overlap, exhaustiveness |
//! | `E0909` | effects: sorted, without duplicates, containing every callee's |
//! | `E0910` | call graph: acyclic apart from direct self-recursion; `decreases` exactly where required |
//! | `E0911` | ghost/executable separation |
//! | `E0912` | site numbering (dense pre-order from 0) |
//! | `E0913` | specification context: `old`, `result`, `self`, quantifiers and which locals may be mentioned |
//! | `E0914` | intrinsics: exact signatures; the `print_str` argument |
//! | `E0915` | examples |
//! | `E0916` | bounds checks and checked indices |
//! | `E0917` | locals tables: parameters first, unique origins, temporaries immutable |
//! | `E0918` | loops: non-empty `decreases`; clauses over definitely initialized locals; a head that never completes normally has an empty body and the condition `false` |
//! | `E0919` | constants: `ConstDef.value` is a closed literal tree of type `ty` |
//!
//! [0.2] The range `E0920`–`E0939` holds the well-formedness rules of the 0.2 additions
//! (ch. 03 §6.3). This validator implements the 0.1 profile: it refuses every 0.2 type with
//! `E0901` and every other 0.2 node with the code of the rule that would check it, with the
//! message `… not supported in 0.1`. The rules themselves are plan lane L5.
//!
//! | Code | Rule |
//! | --- | --- |
//! | `E0920` | variant provenance: every `Proj::Variant(k)` is dominated by a matching `VariantCheck`; `Tag` and `VariantCheck` on enum or `Option` places |
//! | `E0921` | range provenance: every `Proj::Range(lo, hi)` names the checked ends of a dominating `RangeCheck` on the same place, and is the last projection |
//! | `E0922` | `Break`/`Continue` depth: an enclosing `While` of the same body exists, outside its own head |
//! | `E0923` | drops and linearity: `Drop` only on initialised affine places; every affine local uninitialised at `Return` except the result; linear values consumed |
//! | `E0924` | `Spawn` and `WithLock`: callee signatures, no loan arguments to `Spawn`, lock callee total with effects ⊆ {`alloc`}, statement effects |
//! | `E0925` | intrinsic schema: every `Heap`, `Sync` and `Host` record matches its schema at its instantiation, with `Intrinsic`-origin clauses |
//! | `E0926` | partial call graph: a function that is not partial calls no partial function |
//! | `E0927` | writes: no write or exclusive loan through a `Deref` of `Shared` |

use crate::build::{intrinsic_func, INTRINSICS};
use crate::pretty;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashSet};

#[cfg(test)]
mod tests;

pub const E_STRUCTURE: &str = "E0900";
pub const E_TYPE_FORMATION: &str = "E0901";
pub const E_EXEC_TYPING: &str = "E0902";
pub const E_SPEC_TYPING: &str = "E0903";
pub const E_INIT: &str = "E0904";
pub const E_LOANS: &str = "E0905";
pub const E_WRITES: &str = "E0906";
pub const E_EXITS: &str = "E0907";
pub const E_PATTERNS: &str = "E0908";
pub const E_EFFECTS: &str = "E0909";
pub const E_CALL_GRAPH: &str = "E0910";
pub const E_GHOST: &str = "E0911";
pub const E_SITES: &str = "E0912";
pub const E_SPEC_CONTEXT: &str = "E0913";
pub const E_INTRINSIC: &str = "E0914";
pub const E_EXAMPLE: &str = "E0915";
pub const E_BOUNDS: &str = "E0916";
pub const E_LOCALS: &str = "E0917";
pub const E_LOOPS: &str = "E0918";
pub const E_CONSTANTS: &str = "E0919";
/// [0.2] Variant provenance (`Tag`, `VariantCheck`, `Proj::Variant`).
pub const E_VARIANT_PROVENANCE: &str = "E0920";
/// [0.2] Range provenance (`RangeCheck`, `Proj::Range`).
pub const E_RANGE_PROVENANCE: &str = "E0921";
/// [0.2] `Break`/`Continue` depth.
pub const E_LOOP_DEPTH: &str = "E0922";
/// [0.2] Drops and linearity.
pub const E_DROPS: &str = "E0923";
/// [0.2] `Spawn`/`WithLock` signatures, loan arguments and lock effects.
pub const E_TASKS: &str = "E0924";
/// [0.2] Intrinsic schema of `Heap`, `Sync` and `Host` records.
pub const E_INTRINSIC_SCHEMA: &str = "E0925";
/// [0.2] Partial call graph: a total function calls no partial function.
pub const E_PARTIAL: &str = "E0926";
/// [0.2] Write or exclusive loan through `Shared`.
pub const E_SHARED_WRITE: &str = "E0927";

/// Validate a complete 0.1 program: every rule of ch. 03 §3, including that `entry` is the
/// root module's `main`.
pub fn validate(p: &Program) -> Result<(), Vec<Diagnostic>> {
    run(p, true)
}

/// As [`validate`], but `entry` may be absent (partial programs built in tests). When it is
/// present it is checked as in [`validate`].
pub fn validate_partial(p: &Program) -> Result<(), Vec<Diagnostic>> {
    run(p, false)
}

fn run(p: &Program, require_entry: bool) -> Result<(), Vec<Diagnostic>> {
    let mut v = V { p, diags: Vec::new() };
    v.type_table();
    if !v.diags.is_empty() {
        // Everything below resolves types through the type table.
        return Err(v.diags);
    }
    v.intrinsic_records();
    v.refine_preds();
    v.consts();
    for (i, f) in p.spec_fns.iter().enumerate() {
        v.spec_fn(SpecFnId(i as u32), f);
    }
    for (i, l) in p.lemmas.iter().enumerate() {
        v.lemma(LemmaId(i as u32), l);
    }
    for (i, f) in p.fns.iter().enumerate() {
        v.func(FnId(i as u32), f);
    }
    v.examples();
    v.entry(require_entry);
    v.names();
    v.call_graphs();
    if v.diags.is_empty() {
        Ok(())
    } else {
        Err(v.diags)
    }
}

/// `-?(0|[1-9][0-9]*)`, not `-0`: the canonical decimal of an integer constant or pattern.
pub fn canonical_decimal(s: &str) -> Option<BigInt> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    if s.starts_with('-') && digits == "0" {
        return None;
    }
    s.parse().ok()
}

fn int_in_range(t: IntTy, v: &BigInt) -> bool {
    // Exact for every integer type, so that a 128-bit type in untrusted Core never panics.
    *v >= t.min_big() && *v <= t.max_big()
}

fn truncate(s: String) -> String {
    const MAX: usize = 240;
    if s.chars().count() <= MAX {
        s
    } else {
        let mut t: String = s.chars().take(MAX).collect();
        t.push('…');
        t
    }
}

struct V<'p> {
    p: &'p Program,
    diags: Vec<Diagnostic>,
}

/// Which locals a specification expression may mention.
#[derive(Clone, Copy)]
enum Access<'a> {
    /// None: a closed expression.
    Closed,
    /// Parameters only (`index < nparams`).
    Params,
    /// Locals definitely initialized at this point.
    Init(&'a [bool]),
}

#[derive(Clone, Copy)]
struct SpecCx<'a> {
    item: &'a str,
    locals: &'a [LocalDecl],
    nparams: usize,
    access: Access<'a>,
    /// The type of `result`, where it is allowed.
    result: Option<&'a Ty>,
    old_ok: bool,
    inside_old: bool,
    /// The type of `self`, in a refinement predicate.
    self_ty: Option<&'a Ty>,
    quantifiers_ok: bool,
}

impl<'a> SpecCx<'a> {
    fn closed(item: &'a str) -> Self {
        SpecCx {
            item,
            locals: &[],
            nparams: 0,
            access: Access::Closed,
            result: None,
            old_ok: false,
            inside_old: false,
            self_ty: None,
            quantifiers_ok: true,
        }
    }

    fn over(item: &'a str, locals: &'a [LocalDecl], nparams: usize, access: Access<'a>) -> Self {
        SpecCx { locals, nparams, access, ..SpecCx::closed(item) }
    }
}

/// A pattern of either kind, for the shared exhaustiveness check.
#[derive(Clone, Debug, PartialEq)]
enum Pat {
    Some,
    None,
    Variant(u32),
    Int(String),
    Bool(bool),
    Wildcard,
    /// [0.2] A binding pattern on a payload variant; refused by this 0.1 validator.
    Bind(u32),
}

impl From<&Pattern> for Pat {
    fn from(p: &Pattern) -> Pat {
        match p {
            Pattern::Some(_) => Pat::Some,
            Pattern::None => Pat::None,
            Pattern::Variant(i) => Pat::Variant(*i),
            Pattern::Int(s) => Pat::Int(s.clone()),
            Pattern::Bool(b) => Pat::Bool(*b),
            Pattern::Wildcard => Pat::Wildcard,
            Pattern::Bind { variant, .. } => Pat::Bind(*variant),
        }
    }
}

impl From<&SpecPattern> for Pat {
    fn from(p: &SpecPattern) -> Pat {
        match p {
            SpecPattern::Some(_) => Pat::Some,
            SpecPattern::None => Pat::None,
            SpecPattern::Variant(i) => Pat::Variant(*i),
            SpecPattern::Int(s) => Pat::Int(s.clone()),
            SpecPattern::Bool(b) => Pat::Bool(*b),
            SpecPattern::Wildcard => Pat::Wildcard,
            SpecPattern::Bind { variant, .. } => Pat::Bind(*variant),
        }
    }
}

impl<'p> V<'p> {
    fn err(&mut self, code: &str, span: Span, msg: String) {
        self.diags.push(Diagnostic::error(
            code,
            span,
            format!("internal compiler error: ill-formed Core: {}", truncate(msg)),
        ));
    }

    fn span_ok(&mut self, span: Span, what: impl std::fmt::Display) {
        if span.is_dummy() {
            return;
        }
        if span.file.0 as usize >= self.p.files.len() || span.lo > span.hi {
            self.err(
                E_STRUCTURE,
                Span::DUMMY,
                format!("{what}: span {}:{}..{} does not lie in a file of the program", span.file.0, span.lo, span.hi),
            );
        }
    }

    fn ty_s(&self, t: &Ty) -> String {
        pretty::ty(self.p, t)
    }

    // -----------------------------------------------------------------------------------------
    // Type helpers that never panic and never loop (refinement chains are bounded by the size
    // of the type table).

    fn def(&self, id: TypeId) -> Option<&'p TypeDef> {
        self.p.types.get(id.index())
    }

    fn strip<'t>(&'t self, t: &'t Ty) -> &'t Ty {
        let mut cur = t;
        for _ in 0..=self.p.types.len() {
            match cur {
                Ty::Refined(id) => match self.def(*id) {
                    Some(TypeDef::Refine(r)) => cur = &r.base,
                    _ => return cur,
                },
                _ => return cur,
            }
        }
        cur
    }

    /// Strip refinements, and view `nat` as `int` (the carrier of a value-preserving coercion).
    fn carrier<'t>(&'t self, t: &'t Ty) -> &'t Ty {
        match self.strip(t) {
            Ty::MathNat => &Ty::MathInt,
            other => other,
        }
    }

    fn is_scalar(&self, t: &Ty) -> bool {
        matches!(self.strip(t), Ty::Bool | Ty::Int(_) | Ty::Enum(_))
    }

    fn is_copy(&self, t: &Ty) -> bool {
        match t {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Enum(_) | Ty::Refined(_) => true,
            Ty::Array(e, _) | Ty::Option(e) => self.is_copy(e),
            Ty::Struct(id) => matches!(self.def(*id), Some(TypeDef::Struct(s)) if s.copy),
            Ty::Slice(_) => false,
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) => true,
            // [0.2] Refused by type formation (`wf_ty`); the answer only keeps this total.
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => false,
            Ty::MathMap(..) | Ty::MathSet(_) => true,
        }
    }

    fn struct_def(&self, id: TypeId) -> Option<&'p StructDef> {
        match self.def(id) {
            Some(TypeDef::Struct(s)) => Some(s),
            _ => None,
        }
    }

    fn enum_def(&self, id: TypeId) -> Option<&'p EnumDef> {
        match self.def(id) {
            Some(TypeDef::Enum(e)) => Some(e),
            _ => None,
        }
    }

    /// Type formation. `spec_ok`: `int`, `nat` and `Seq` are allowed; `slice_ok`: the type may
    /// be a slice (the referent of a reference parameter, or a specification position).
    fn wf_ty(&mut self, t: &Ty, spec_ok: bool, slice_ok: bool, span: Span, what: &dyn Fn() -> String) -> bool {
        let bad = |v: &mut Self, msg: &str| {
            let w = what();
            let ts = v.ty_s(t);
            v.err(E_TYPE_FORMATION, span, format!("{w}: type `{ts}`: {msg}"));
            false
        };
        match t {
            Ty::Int(it) if it.is_wide() => bad(self, "128-bit integers: not supported in 0.1"),
            Ty::Unit | Ty::Bool | Ty::Int(_) => true,
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => {
                bad(self, "heap, lock, atomic and task types: not supported in 0.1")
            }
            Ty::MathMap(..) | Ty::MathSet(_) => bad(self, "`Map` and `Set`: not supported in 0.1"),
            Ty::Array(e, n) => {
                if *n > 65535 {
                    return bad(self, "array length exceeds 65535");
                }
                if !self.wf_ty(e, false, false, span, what) {
                    return false;
                }
                if !self.is_scalar(e) {
                    return bad(self, "array elements must be scalars");
                }
                true
            }
            Ty::Slice(e) => {
                if !slice_ok {
                    return bad(self, "a slice occurs only as the referent of a reference parameter");
                }
                if !self.wf_ty(e, false, false, span, what) {
                    return false;
                }
                if !self.is_scalar(e) {
                    return bad(self, "slice elements must be scalars");
                }
                true
            }
            Ty::Option(e) => {
                if !self.wf_ty(e, false, false, span, what) {
                    return false;
                }
                if !self.is_copy(e) {
                    return bad(self, "the payload of Option must be an executable Copy type");
                }
                true
            }
            Ty::Struct(id) => {
                if self.struct_def(*id).is_none() {
                    return bad(self, "does not name a struct definition");
                }
                true
            }
            Ty::Enum(id) => {
                if self.enum_def(*id).is_none() {
                    return bad(self, "does not name an enum definition");
                }
                true
            }
            Ty::Refined(id) => {
                if !matches!(self.def(*id), Some(TypeDef::Refine(_))) {
                    return bad(self, "does not name a refinement definition");
                }
                true
            }
            Ty::MathInt | Ty::MathNat => {
                if !spec_ok {
                    return bad(self, "a specification-only type in an executable position");
                }
                true
            }
            Ty::Seq(e) => {
                if !spec_ok {
                    return bad(self, "a specification-only type in an executable position");
                }
                self.wf_ty(e, true, false, span, what)
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Phase 1: the type table.

    fn type_table(&mut self) {
        let p = self.p;
        for (i, d) in p.types.iter().enumerate() {
            let name = d.name().to_string();
            let span = match d {
                TypeDef::Struct(s) => s.span,
                TypeDef::Enum(e) => e.span,
                TypeDef::Refine(r) => r.span,
            };
            self.span_ok(span, format_args!("type #{i} {name}"));
            match d {
                TypeDef::Struct(s) => {
                    if s.linear || s.origin.is_some() {
                        self.err(E_TYPE_FORMATION, s.span, format!("struct {name}: linear and synthetic structs: not supported in 0.1"));
                    }
                    let mut names = BTreeSet::new();
                    for f in &s.fields {
                        if !names.insert(f.name.as_str()) {
                            self.err(E_TYPE_FORMATION, s.span, format!("struct {name}: duplicate field `{}`", f.name));
                        }
                        let what = || format!("struct {name}, field `{}`", f.name);
                        if !self.wf_ty(&f.ty, false, false, s.span, &what) {
                            continue;
                        }
                        let ok = self.is_scalar(&f.ty) || matches!(f.ty, Ty::Array(..) | Ty::Struct(_));
                        if !ok {
                            let ts = self.ty_s(&f.ty);
                            self.err(
                                E_TYPE_FORMATION,
                                s.span,
                                format!("struct {name}, field `{}`: `{ts}` is not a field type (scalars, arrays and structs only)", f.name),
                            );
                        }
                    }
                }
                TypeDef::Enum(e) => {
                    if e.variants.is_empty() {
                        self.err(E_TYPE_FORMATION, e.span, format!("enum {name} has no variants"));
                    }
                    if !e.payloads.is_empty() || e.origin.is_some() {
                        self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: payload and synthetic enums: not supported in 0.1"));
                    }
                    let mut names = BTreeSet::new();
                    for v in &e.variants {
                        if !names.insert(v.as_str()) {
                            self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: duplicate variant `{v}`"));
                        }
                    }
                }
                TypeDef::Refine(r) => {
                    let what = || format!("refinement {name}, base type");
                    self.wf_ty(&r.base, false, false, r.span, &what);
                }
            }
        }
        // Refinement chains must be acyclic before anything strips them.
        for (i, d) in p.types.iter().enumerate() {
            if let TypeDef::Refine(_) = d {
                let mut seen = BTreeSet::new();
                let mut cur = TypeId(i as u32);
                loop {
                    if !seen.insert(cur) {
                        self.err(E_TYPE_FORMATION, Span::DUMMY, format!("refinement {} is cyclic", d.name()));
                        break;
                    }
                    match self.def(cur) {
                        Some(TypeDef::Refine(r)) => match &r.base {
                            Ty::Refined(next) => cur = *next,
                            _ => break,
                        },
                        _ => break,
                    }
                }
            }
        }
        if !self.diags.is_empty() {
            return;
        }
        for (i, d) in p.types.iter().enumerate() {
            match d {
                TypeDef::Refine(r) => {
                    if !self.is_scalar(&r.base) {
                        let bs = self.ty_s(&r.base);
                        self.err(E_TYPE_FORMATION, r.span, format!("refinement {}: base `{bs}` is not a scalar", r.name));
                    }
                }
                TypeDef::Struct(s) => {
                    if s.copy {
                        for f in &s.fields {
                            if !self.is_copy(&f.ty) {
                                self.err(
                                    E_TYPE_FORMATION,
                                    s.span,
                                    format!("struct {} derives Copy but field `{}` is not Copy", s.name, f.name),
                                );
                            }
                        }
                    }
                    // By-value recursion.
                    let mut stack = vec![(TypeId(i as u32), 0usize)];
                    let mut on_path = vec![TypeId(i as u32)];
                    let mut reported = false;
                    while let Some((id, k)) = stack.pop() {
                        let fields = self.struct_def(id).map(|s| s.fields.as_slice()).unwrap_or(&[]);
                        if k < fields.len() {
                            stack.push((id, k + 1));
                            if let Ty::Struct(next) = &fields[k].ty {
                                if *next == TypeId(i as u32) {
                                    if !reported {
                                        self.err(E_TYPE_FORMATION, s.span, format!("struct {} contains itself by value", s.name));
                                        reported = true;
                                    }
                                } else if !on_path.contains(next) {
                                    on_path.push(*next);
                                    stack.push((*next, 0));
                                }
                            }
                        } else {
                            on_path.retain(|x| *x != id);
                        }
                    }
                }
                TypeDef::Enum(_) => {}
            }
        }
    }

    /// The fixed output records retain their indices. At most one additional record
    /// may implement input, with its exact effect, return type and empty contract.
    fn intrinsic_records(&mut self) {
        let p = self.p;
        for (k, i) in INTRINSICS.iter().enumerate() {
            match p.fns.get(k) {
                Some(f) if *f == intrinsic_func(*i) => {}
                Some(f) => self.err(
                    E_INTRINSIC,
                    Span::DUMMY,
                    format!("fns[{k}] ({}) is not the exact record of intrinsic {i:?} (module `@builtin`, its source name, public, not a test, Span::DUMMY, effect io, no contract, no body, parameter `x` as local 0 where it has one)", f.name),
                ),
                None => self.err(E_INTRINSIC, Span::DUMMY, format!("fns[{k}] must be the record of intrinsic {i:?}")),
            }
        }
        let mut optional = Vec::new();
        for (k, f) in p.fns.iter().enumerate().skip(INTRINSICS.len()) {
            let Some(i) = f.intrinsic else { continue };
            if i.is_02() {
                self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({}): intrinsic {i:?}: not supported in 0.1", f.name));
                continue;
            }
            if !matches!(i, Intrinsic::ReadByte | Intrinsic::Host(_)) || optional.contains(&i) || *f != intrinsic_func(i) {
                self.err(E_INTRINSIC, f.span, format!("fns[{k}] ({}) is an invalid or duplicate input intrinsic", f.name));
            }
            optional.push(i);
        }
    }

    fn refine_preds(&mut self) {
        let p = self.p;
        for d in &p.types {
            if let TypeDef::Refine(r) = d {
                let item = r.name.to_string();
                let mut cx = SpecCx::closed(&item);
                cx.self_ty = Some(&r.base);
                cx.quantifiers_ok = false;
                let mut seen = BTreeSet::new();
                self.spec(&cx, &r.pred, &mut Vec::new(), &mut seen);
                self.expect_ty(&cx, &r.pred, &Ty::Bool, "refinement predicate");
            }
        }
    }

    fn consts(&mut self) {
        let p = self.p;
        for c in &p.consts {
            let item = c.name.to_string();
            self.span_ok(c.span, &item);
            let what = || format!("const {item}");
            if !self.wf_ty(&c.ty, false, false, c.span, &what) {
                continue;
            }
            let cx = SpecCx::closed(&item);
            let mut seen = BTreeSet::new();
            self.spec(&cx, &c.value, &mut Vec::new(), &mut seen);
            if c.value.ty != c.ty {
                let (a, b) = (self.ty_s(&c.value.ty), self.ty_s(&c.ty));
                self.err(E_SPEC_TYPING, c.span, format!("const {item}: the value has type `{a}`, declared `{b}`"));
            }
            if let Some(why) = self.literal_tree(&c.value, &c.ty) {
                let vs = pretty::spec(p, &[], &c.value);
                self.err(E_CONSTANTS, c.span, format!("const {item}: `{vs}` is not a closed literal tree of its type: {why}"));
            }
        }
    }

    /// `None` when `e` is a literal tree of type `t` (the shape of an evaluated constant):
    /// integer and Boolean literals, `Struct`, `Array` (never `Repeat`), `Some`, `None`,
    /// `Variant` (and `()` for the unit type), with a `Coerce` of a base-typed literal at each
    /// scalar leaf whose type is refined. Otherwise the reason.
    fn literal_tree(&self, e: &Spec, t: &Ty) -> Option<String> {
        if e.ty != *t {
            let (a, b) = (self.ty_s(&e.ty), self.ty_s(t));
            return Some(format!("a node of type `{a}` where `{b}` is expected"));
        }
        let unit_variant = |e: &Spec| matches!(&e.kind, SpecKind::Variant(_, _, payload) if payload.is_empty());
        let leaf = |e: &Spec| matches!(e.kind, SpecKind::Int(_) | SpecKind::Bool(_)) || unit_variant(e);
        match t {
            Ty::Refined(_) => match &e.kind {
                SpecKind::Coerce(inner) if leaf(inner) && inner.ty == *self.strip(t) => None,
                _ => Some("a scalar leaf of refined type must be `Coerce` of a literal of the base type".into()),
            },
            Ty::Unit => (!matches!(e.kind, SpecKind::Unit)).then(|| "expected `()`".into()),
            Ty::Bool => (!matches!(e.kind, SpecKind::Bool(_))).then(|| "expected a Boolean literal".into()),
            Ty::Int(_) => (!matches!(e.kind, SpecKind::Int(_))).then(|| "expected an integer literal".into()),
            Ty::Enum(_) => (!unit_variant(e)).then(|| "expected a variant without payload".into()),
            Ty::Array(elem, _) => match &e.kind {
                SpecKind::Array(xs) => xs.iter().find_map(|x| self.literal_tree(x, elem)),
                _ => Some("an array value must be an `Array` literal (never `Repeat`)".into()),
            },
            Ty::Option(elem) => match &e.kind {
                SpecKind::Some(x) => self.literal_tree(x, elem),
                SpecKind::None => None,
                _ => Some("expected `Some` or `None`".into()),
            },
            Ty::Struct(id) => match (&e.kind, self.struct_def(*id)) {
                (SpecKind::Struct(_, xs), Some(sd)) if xs.len() == sd.fields.len() => {
                    xs.iter().zip(&sd.fields).find_map(|(x, f)| self.literal_tree(x, &f.ty))
                }
                _ => Some("expected a struct literal".into()),
            },
            _ => Some("not a constant type".into()),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Specification expressions.

    fn expect_ty(&mut self, cx: &SpecCx, e: &Spec, want: &Ty, what: &str) {
        if e.ty != *want {
            let (a, b) = (self.ty_s(&e.ty), self.ty_s(want));
            let es = pretty::spec(self.p, cx.locals, e);
            self.err(E_SPEC_TYPING, e.span, format!("{}: {what} `{es}` has type `{a}`, expected `{b}`", cx.item));
        }
    }

    fn spec_err(&mut self, code: &str, cx: &SpecCx, e: &Spec, msg: String) {
        let es = pretty::spec(self.p, cx.locals, e);
        self.err(code, e.span, format!("{}: in `{es}`: {msg}", cx.item));
    }

    fn bind(&mut self, cx: &SpecCx, b: &Binder, ranged_ok: bool, scope: &mut Vec<(BoundId, Ty)>, seen: &mut BTreeSet<u32>, at: &Spec) {
        if !seen.insert(b.id.0) {
            self.spec_err(E_SPEC_TYPING, cx, at, format!("bound variable ${} (`{}`) is bound twice in this item", b.id.0, b.name));
        }
        let what = || format!("{}: binder `{}`", cx.item, b.name);
        self.wf_ty(&b.ty, true, true, at.span, &what);
        if let Some(r) = &b.range {
            if !ranged_ok {
                self.spec_err(E_SPEC_TYPING, cx, at, format!("binder `{}` has a range outside a quantifier", b.name));
            }
            if b.ty != Ty::MathInt {
                self.spec_err(E_SPEC_TYPING, cx, at, format!("ranged binder `{}` must have type int", b.name));
            }
            for endpoint in [&r.0, &r.1] {
                self.spec(cx, endpoint, scope, seen);
                self.expect_ty(cx, endpoint, &Ty::MathInt, "quantifier range endpoint");
            }
        }
        scope.push((b.id, b.ty.clone()));
    }

    fn spec_pattern(&mut self, cx: &SpecCx, scrut: &Spec, pat: &SpecPattern, scope: &mut Vec<(BoundId, Ty)>, seen: &mut BTreeSet<u32>, at: &Spec) -> usize {
        if let SpecPattern::Some(Some(b)) = pat {
            let payload = match self.strip(&scrut.ty) {
                Ty::Option(t) => Some((**t).clone()),
                _ => None,
            };
            self.bind(cx, b, false, scope, seen, at);
            if let Some(t) = payload {
                if b.ty != t {
                    let (a, w) = (self.ty_s(&b.ty), self.ty_s(&t));
                    self.spec_err(E_PATTERNS, cx, at, format!("payload binder `{}` has type `{a}`, the payload is `{w}`", b.name));
                }
            }
            1
        } else {
            0
        }
    }

    /// Type-check a specification expression (every node), reporting and continuing.
    fn spec(&mut self, cx: &SpecCx, e: &Spec, scope: &mut Vec<(BoundId, Ty)>, seen: &mut BTreeSet<u32>) {
        let p = self.p;
        if !e.span.is_dummy() {
            self.span_ok(e.span, cx.item);
        }
        let what = || format!("{}: specification expression", cx.item);
        if !self.wf_ty(&e.ty, true, true, e.span, &what) {
            return;
        }
        match &e.kind {
            SpecKind::Local(l) => {
                if matches!(cx.access, Access::Closed) && !cx.inside_old {
                    self.spec_err(E_SPEC_CONTEXT, cx, e, "a closed expression mentions a local".into());
                    return;
                }
                let Some(d) = cx.locals.get(l.index()) else {
                    self.spec_err(E_STRUCTURE, cx, e, format!("local #{} does not exist", l.0));
                    return;
                };
                if d.ty != e.ty {
                    let (a, b) = (self.ty_s(&e.ty), self.ty_s(&d.ty));
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("node type `{a}` differs from the local's type `{b}`"));
                }
                let access = if cx.inside_old { Access::Params } else { cx.access };
                match access {
                    Access::Closed => self.spec_err(E_SPEC_CONTEXT, cx, e, "a closed expression mentions a local".into()),
                    Access::Params => {
                        if l.index() >= cx.nparams {
                            let why = if cx.inside_old { "inside `old` only parameters may occur" } else { "only parameters may occur here" };
                            self.spec_err(E_SPEC_CONTEXT, cx, e, why.into());
                        }
                    }
                    Access::Init(init) => {
                        if !init.get(l.index()).copied().unwrap_or(false) {
                            self.spec_err(E_INIT, cx, e, "local is not definitely initialized here".into());
                        }
                    }
                }
            }
            SpecKind::Bound(b) => match scope.iter().rev().find(|(id, _)| id == b) {
                None => self.spec_err(E_SPEC_TYPING, cx, e, format!("bound variable ${} is not in scope", b.0)),
                Some((_, t)) => {
                    if *t != e.ty {
                        let (a, w) = (self.ty_s(&e.ty), self.ty_s(t));
                        self.spec_err(E_SPEC_TYPING, cx, e, format!("node type `{a}` differs from the binder's `{w}`"));
                    }
                }
            },
            SpecKind::SelfValue => match cx.self_ty {
                None => self.spec_err(E_SPEC_CONTEXT, cx, e, "`self` outside a refinement predicate".into()),
                Some(t) => {
                    if *t != e.ty {
                        self.expect_ty(cx, e, &t.clone(), "`self`");
                    }
                }
            },
            SpecKind::Result => {
                if cx.inside_old {
                    self.spec_err(E_SPEC_CONTEXT, cx, e, "`result` inside `old`".into());
                } else {
                    match cx.result {
                        None => self.spec_err(E_SPEC_CONTEXT, cx, e, "`result` is allowed only in `ensures` of a function returning a value".into()),
                        Some(t) => {
                            if *t != e.ty {
                                self.expect_ty(cx, e, &t.clone(), "`result`");
                            }
                        }
                    }
                }
            }
            SpecKind::Old(x) => {
                if !cx.old_ok {
                    self.spec_err(E_SPEC_CONTEXT, cx, e, "`old` is not allowed here".into());
                }
                let mut inner = *cx;
                inner.inside_old = true;
                self.spec(&inner, x, scope, seen);
                if x.ty != e.ty {
                    self.expect_ty(cx, x, &e.ty, "operand of `old`");
                }
            }
            SpecKind::Int(s) => match canonical_decimal(s) {
                None => self.spec_err(E_SPEC_TYPING, cx, e, format!("`{s}` is not a canonical decimal")),
                Some(v) => match &e.ty {
                    Ty::MathInt => {}
                    Ty::MathNat => {
                        if v < BigInt::from(0) {
                            self.spec_err(E_SPEC_TYPING, cx, e, "negative nat literal".into());
                        }
                    }
                    Ty::Int(t) => {
                        if !int_in_range(*t, &v) {
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("literal out of range of {t}"));
                        }
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "an integer literal must have type int, nat or a machine integer type".into()),
                },
            },
            SpecKind::Bool(_) => self.expect_ty(cx, e, &Ty::Bool, "boolean literal"),
            SpecKind::Unit => self.expect_ty(cx, e, &Ty::Unit, "unit literal"),
            SpecKind::IntMin(t) | SpecKind::IntMax(t) => self.expect_ty(cx, e, &Ty::Int(*t), "MIN/MAX"),
            SpecKind::Lift(x) => {
                self.spec(cx, x, scope, seen);
                let ok = matches!(self.strip(&x.ty), Ty::Int(_) | Ty::MathNat);
                if !ok {
                    let a = self.ty_s(&x.ty);
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("lifts a `{a}`; only machine integers, their refinements and nat are lifted"));
                }
                self.expect_ty(cx, e, &Ty::MathInt, "lift");
            }
            SpecKind::Coerce(x) => {
                self.spec(cx, x, scope, seen);
                let scalarish = |v: &Self, t: &Ty| v.is_scalar(t) || matches!(v.strip(t), Ty::MathInt | Ty::MathNat);
                if !scalarish(self, &x.ty) || !scalarish(self, &e.ty) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "coercion between non-scalar types".into());
                } else if self.carrier(&x.ty) != self.carrier(&e.ty) {
                    let (a, b) = (self.ty_s(&x.ty), self.ty_s(&e.ty));
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("coercion from `{a}` to `{b}` changes the base type"));
                } else if x.ty == e.ty {
                    self.spec_err(E_SPEC_TYPING, cx, e, "coercion to the same type".into());
                }
            }
            SpecKind::Not(x) => {
                self.spec(cx, x, scope, seen);
                self.expect_ty(cx, x, &Ty::Bool, "operand of `!`");
                self.expect_ty(cx, e, &Ty::Bool, "`!`");
            }
            SpecKind::Neg(x) => {
                self.spec(cx, x, scope, seen);
                self.expect_ty(cx, x, &Ty::MathInt, "operand of negation");
                self.expect_ty(cx, e, &Ty::MathInt, "negation");
            }
            SpecKind::Binary(op, a, b) => {
                self.spec(cx, a, scope, seen);
                self.spec(cx, b, scope, seen);
                use SpecBinOp::*;
                match op {
                    Add | Sub | Mul | Div | Mod => {
                        self.expect_ty(cx, a, &Ty::MathInt, "arithmetic operand");
                        self.expect_ty(cx, b, &Ty::MathInt, "arithmetic operand");
                        self.expect_ty(cx, e, &Ty::MathInt, "arithmetic");
                    }
                    Lt | Le | Gt | Ge => {
                        self.expect_ty(cx, a, &Ty::MathInt, "ordered comparison operand");
                        self.expect_ty(cx, b, &Ty::MathInt, "ordered comparison operand");
                        self.expect_ty(cx, e, &Ty::Bool, "comparison");
                    }
                    Eq | Ne => {
                        if a.ty != b.ty {
                            let (x, y) = (self.ty_s(&a.ty), self.ty_s(&b.ty));
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("equality between `{x}` and `{y}`"));
                        }
                        self.expect_ty(cx, e, &Ty::Bool, "equality");
                    }
                    And | Or | Implies | Iff => {
                        self.expect_ty(cx, a, &Ty::Bool, "logical operand");
                        self.expect_ty(cx, b, &Ty::Bool, "logical operand");
                        self.expect_ty(cx, e, &Ty::Bool, "logical operator");
                    }
                }
            }
            SpecKind::Machine(op, t, args) => {
                for a in args {
                    self.spec(cx, a, scope, seen);
                }
                let cast = matches!(op, MachineOp::Cast | MachineOp::CastWrap);
                let arity = if cast || *op == MachineOp::BitNot { 1 } else { 2 };
                if args.len() != arity {
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("machine operation takes {arity} operands, has {}", args.len()));
                } else {
                    let shift = matches!(op, MachineOp::Shl | MachineOp::ShlWrap | MachineOp::Shr);
                    let first = if cast { Ty::MathInt } else { Ty::Int(*t) };
                    self.expect_ty(cx, &args[0], &first, "machine operand");
                    if arity == 2 {
                        let want = if shift { Ty::Int(IntTy::U32) } else { Ty::Int(*t) };
                        self.expect_ty(cx, &args[1], &want, "machine operand");
                    }
                }
                self.expect_ty(cx, e, &Ty::Int(*t), "machine operation");
            }
            SpecKind::Field(x, i) => {
                self.spec(cx, x, scope, seen);
                match &x.ty {
                    Ty::Struct(id) => match self.struct_def(*id).and_then(|s| s.fields.get(*i as usize)) {
                        Some(f) => {
                            let ft = f.ty.clone();
                            self.expect_ty(cx, e, &ft, "field");
                        }
                        None => self.spec_err(E_SPEC_TYPING, cx, e, format!("no field {i}")),
                    },
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "field of a non-struct".into()),
                }
            }
            SpecKind::View(x) => {
                self.spec(cx, x, scope, seen);
                match &x.ty {
                    Ty::Array(t, _) | Ty::Slice(t) => {
                        let want = Ty::Seq(t.clone());
                        self.expect_ty(cx, e, &want, "view");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "view of a non-array".into()),
                }
            }
            SpecKind::SeqLen(x) => {
                self.spec(cx, x, scope, seen);
                if !matches!(x.ty, Ty::Seq(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "len of a non-sequence".into());
                }
                self.expect_ty(cx, e, &Ty::MathInt, "len");
            }
            SpecKind::SeqIndex(s, i) => {
                self.spec(cx, s, scope, seen);
                self.spec(cx, i, scope, seen);
                self.expect_ty(cx, i, &Ty::MathInt, "sequence index");
                match &s.ty {
                    Ty::Seq(t) => {
                        let t = (**t).clone();
                        self.expect_ty(cx, e, &t, "sequence element");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "index of a non-sequence".into()),
                }
            }
            SpecKind::SeqUpdate(s, i, x) => {
                for c in [s, i, x] {
                    self.spec(cx, c, scope, seen);
                }
                self.expect_ty(cx, i, &Ty::MathInt, "sequence index");
                match &s.ty {
                    Ty::Seq(t) | Ty::Array(t, _) => {
                        let t = (**t).clone();
                        self.expect_ty(cx, x, &t, "updated element");
                        self.expect_ty(cx, e, &s.ty.clone(), "update");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "update of a non-sequence".into()),
                }
            }
            SpecKind::SeqSubrange(s, a, b) => {
                for c in [s, a, b] {
                    self.spec(cx, c, scope, seen);
                }
                self.expect_ty(cx, a, &Ty::MathInt, "subrange bound");
                self.expect_ty(cx, b, &Ty::MathInt, "subrange bound");
                if !matches!(s.ty, Ty::Seq(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "subrange of a non-sequence".into());
                }
                self.expect_ty(cx, e, &s.ty.clone(), "subrange");
            }
            SpecKind::SeqPush(s, x) => {
                self.spec(cx, s, scope, seen);
                self.spec(cx, x, scope, seen);
                match &s.ty {
                    Ty::Seq(t) => {
                        let t = (**t).clone();
                        self.expect_ty(cx, x, &t, "pushed element");
                        self.expect_ty(cx, e, &s.ty.clone(), "push");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "push onto a non-sequence".into()),
                }
            }
            SpecKind::SeqConcat(s, t) => {
                self.spec(cx, s, scope, seen);
                self.spec(cx, t, scope, seen);
                if !matches!(s.ty, Ty::Seq(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "concat of a non-sequence".into());
                }
                self.expect_ty(cx, t, &s.ty.clone(), "concatenated sequence");
                self.expect_ty(cx, e, &s.ty.clone(), "concat");
            }
            SpecKind::SeqEmpty => {
                if !matches!(e.ty, Ty::Seq(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "empty sequence of a non-sequence type".into());
                }
            }
            SpecKind::SeqLit(xs) => {
                for x in xs {
                    self.spec(cx, x, scope, seen);
                }
                match &e.ty {
                    Ty::Seq(t) => {
                        let t = (**t).clone();
                        for x in xs {
                            self.expect_ty(cx, x, &t, "sequence literal element");
                        }
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "sequence literal of a non-sequence type".into()),
                }
            }
            SpecKind::Call(f, args) => {
                for a in args {
                    self.spec(cx, a, scope, seen);
                }
                match p.spec_fns.get(f.index()) {
                    None => self.spec_err(E_STRUCTURE, cx, e, format!("spec function #{} does not exist", f.0)),
                    Some(sf) => {
                        if args.len() != sf.params.len() {
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("{} takes {} arguments, given {}", sf.name, sf.params.len(), args.len()));
                        } else {
                            for (a, l) in args.iter().zip(&sf.params) {
                                if let Some(d) = sf.locals.get(l.index()) {
                                    self.expect_ty(cx, a, &d.ty, "spec function argument");
                                }
                            }
                        }
                        self.expect_ty(cx, e, &sf.ret, "spec function call");
                    }
                }
            }
            SpecKind::If(c, a, b) => {
                for x in [c, a, b] {
                    self.spec(cx, x, scope, seen);
                }
                self.expect_ty(cx, c, &Ty::Bool, "condition");
                self.expect_ty(cx, a, &e.ty, "branch");
                self.expect_ty(cx, b, &e.ty, "branch");
            }
            SpecKind::Match(s, arms) => {
                self.spec(cx, s, scope, seen);
                let pats: Vec<Pat> = arms.iter().map(|a| Pat::from(&a.pattern)).collect();
                self.check_arms(&s.ty, &pats, e.span, cx.item, true);
                for a in arms {
                    let n = self.spec_pattern(cx, s, &a.pattern, scope, seen, e);
                    self.spec(cx, &a.body, scope, seen);
                    self.expect_ty(cx, &a.body, &e.ty, "match arm");
                    for _ in 0..n {
                        scope.pop();
                    }
                }
            }
            SpecKind::Let(b, v, body) => {
                self.spec(cx, v, scope, seen);
                self.bind(cx, b, false, scope, seen, e);
                if b.ty != v.ty {
                    let (x, y) = (self.ty_s(&b.ty), self.ty_s(&v.ty));
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("let binder `{}` of type `{x}` bound to a `{y}`", b.name));
                }
                self.spec(cx, body, scope, seen);
                self.expect_ty(cx, body, &e.ty, "let body");
                scope.pop();
            }
            SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
                if !cx.quantifiers_ok {
                    self.spec_err(E_SPEC_CONTEXT, cx, e, "a quantifier where the expression must be quantifier-free".into());
                }
                if bs.is_empty() {
                    self.spec_err(E_SPEC_TYPING, cx, e, "quantifier without binders".into());
                }
                for b in bs {
                    self.bind(cx, b, true, scope, seen, e);
                }
                self.spec(cx, body, scope, seen);
                self.expect_ty(cx, body, &Ty::Bool, "quantifier body");
                self.expect_ty(cx, e, &Ty::Bool, "quantifier");
                for _ in bs {
                    scope.pop();
                }
            }
            SpecKind::Struct(id, xs) => {
                for x in xs {
                    self.spec(cx, x, scope, seen);
                }
                match self.struct_def(*id) {
                    None => self.spec_err(E_SPEC_TYPING, cx, e, "struct literal of a non-struct type".into()),
                    Some(sd) => {
                        if xs.len() != sd.fields.len() {
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("{} has {} fields, given {}", sd.name, sd.fields.len(), xs.len()));
                        } else {
                            for (x, f) in xs.iter().zip(&sd.fields) {
                                self.expect_ty(cx, x, &f.ty, "struct field value");
                            }
                        }
                        self.expect_ty(cx, e, &Ty::Struct(*id), "struct literal");
                    }
                }
            }
            SpecKind::Array(xs) => {
                for x in xs {
                    self.spec(cx, x, scope, seen);
                }
                match &e.ty {
                    Ty::Array(t, n) if *n as usize == xs.len() => {
                        let t = (**t).clone();
                        for x in xs {
                            self.expect_ty(cx, x, &t, "array element");
                        }
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "array literal whose type is not an array of its length".into()),
                }
            }
            SpecKind::Repeat(x, n) => {
                self.spec(cx, x, scope, seen);
                match &e.ty {
                    Ty::Array(t, m) if m == n => {
                        let t = (**t).clone();
                        self.expect_ty(cx, x, &t, "repeated element");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "repeat whose type is not an array of its length".into()),
                }
            }
            SpecKind::Some(x) => {
                self.spec(cx, x, scope, seen);
                match &e.ty {
                    Ty::Option(t) => {
                        let t = (**t).clone();
                        self.expect_ty(cx, x, &t, "Some payload");
                    }
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "Some of a non-Option type".into()),
                }
            }
            SpecKind::None => {
                if !matches!(e.ty, Ty::Option(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "None of a non-Option type".into());
                }
            }
            SpecKind::Variant(_, _, payload) if !payload.is_empty() => {
                self.spec_err(E_SPEC_TYPING, cx, e, "a variant with a payload: not supported in 0.1".into())
            }
            SpecKind::MapEmpty
            | SpecKind::MapInsert(..)
            | SpecKind::MapRemove(..)
            | SpecKind::MapGet(..)
            | SpecKind::MapDom(_)
            | SpecKind::SetEmpty
            | SpecKind::SetInsert(..)
            | SpecKind::SetRemove(..)
            | SpecKind::SetContains(..)
            | SpecKind::SetLen(_)
            | SpecKind::Tag(_)
            | SpecKind::Capacity(_) => {
                self.spec_err(E_SPEC_TYPING, cx, e, "`Map`, `Set`, tag and capacity terms: not supported in 0.1".into())
            }
            SpecKind::Variant(id, i, _) => match self.enum_def(*id) {
                None => self.spec_err(E_SPEC_TYPING, cx, e, "variant of a non-enum type".into()),
                Some(ed) => {
                    if *i as usize >= ed.variants.len() {
                        self.spec_err(E_SPEC_TYPING, cx, e, format!("{} has no variant {i}", ed.name));
                    }
                    self.expect_ty(cx, e, &Ty::Enum(*id), "variant");
                }
            },
        }
    }

    /// Patterns of a `Switch`, spec `match` or ghost `match`: types, order, overlap and
    /// exhaustiveness over the scrutinee's base type.
    fn check_arms(&mut self, scrut: &Ty, pats: &[Pat], span: Span, item: &str, spec: bool) {
        enum Dom {
            Option,
            Bool,
            Enum(usize),
            Int(IntTy),
            Math(bool),
        }
        let dom = match self.strip(scrut) {
            Ty::Option(_) => Dom::Option,
            Ty::Bool => Dom::Bool,
            Ty::Enum(id) => Dom::Enum(self.enum_def(*id).map(|e| e.variants.len()).unwrap_or(0)),
            Ty::Int(t) => Dom::Int(*t),
            Ty::MathInt if spec => Dom::Math(false),
            Ty::MathNat if spec => Dom::Math(true),
            _ => {
                let s = self.ty_s(scrut);
                self.err(E_PATTERNS, span, format!("{item}: cannot branch on a value of type `{s}`"));
                return;
            }
        };
        if pats.is_empty() {
            self.err(E_PATTERNS, span, format!("{item}: a branch with no arms"));
            return;
        }
        let mut keys: BTreeSet<String> = BTreeSet::new();
        let mut wildcard = false;
        for (k, pat) in pats.iter().enumerate() {
            if wildcard {
                self.err(E_PATTERNS, span, format!("{item}: arm {k} follows a wildcard arm"));
                return;
            }
            let key = match (pat, &dom) {
                (Pat::Wildcard, _) => {
                    wildcard = true;
                    continue;
                }
                (Pat::Some, Dom::Option) => "some".to_string(),
                (Pat::None, Dom::Option) => "none".to_string(),
                (Pat::Bool(b), Dom::Bool) => b.to_string(),
                (Pat::Variant(i), Dom::Enum(n)) => {
                    if *i as usize >= *n {
                        self.err(E_PATTERNS, span, format!("{item}: arm {k}: no variant {i}"));
                    }
                    format!("v{i}")
                }
                (Pat::Int(s), Dom::Int(_)) | (Pat::Int(s), Dom::Math(_)) => match canonical_decimal(s) {
                    None => {
                        self.err(E_PATTERNS, span, format!("{item}: arm {k}: `{s}` is not a canonical decimal"));
                        continue;
                    }
                    Some(v) => {
                        let ok = match &dom {
                            Dom::Int(t) => int_in_range(*t, &v),
                            Dom::Math(nat) => !*nat || v >= BigInt::from(0),
                            _ => true,
                        };
                        if !ok {
                            self.err(E_PATTERNS, span, format!("{item}: arm {k}: `{s}` is outside the scrutinee's type"));
                        }
                        v.to_string()
                    }
                },
                (Pat::Bind(i), _) => {
                    self.err(E_PATTERNS, span, format!("{item}: arm {k}: binding pattern on variant {i}: not supported in 0.1"));
                    continue;
                }
                (pat, _) => {
                    let s = self.ty_s(scrut);
                    self.err(E_PATTERNS, span, format!("{item}: arm {k}: pattern {pat:?} does not fit a scrutinee of type `{s}`"));
                    continue;
                }
            };
            if !keys.insert(key.clone()) {
                self.err(E_PATTERNS, span, format!("{item}: arm {k} repeats an earlier pattern ({key})"));
            }
        }
        let domain: Option<u128> = match &dom {
            Dom::Option | Dom::Bool => Some(2),
            Dom::Enum(n) => Some(*n as u128),
            Dom::Int(t) => Some(1u128 << t.bits().min(127)).filter(|_| t.bits() < 128),
            Dom::Math(_) => None,
        };
        let covered = keys.len() as u128;
        let full = domain.is_some_and(|d| covered >= d);
        if wildcard && full {
            self.err(E_PATTERNS, span, format!("{item}: the wildcard arm is unreachable (the earlier arms are exhaustive)"));
        }
        if !wildcard && !full {
            self.err(E_PATTERNS, span, format!("{item}: the arms are not exhaustive and there is no wildcard arm"));
        }
    }

    // -----------------------------------------------------------------------------------------
    // Locals tables.

    fn locals_table(&mut self, item: &str, locals: &[LocalDecl], params: &[(LocalId, Option<ParamMode>)], exec: bool) {
        for (i, (l, _)) in params.iter().enumerate() {
            if l.index() != i {
                self.err(E_LOCALS, Span::DUMMY, format!("{item}: parameter {i} is local #{}; parameters must be locals 0..n in order", l.0));
            }
        }
        let mode_of = |l: usize| params.iter().find(|(x, _)| x.index() == l).and_then(|(_, m)| *m);
        // LocalOrigin already distinguishes user names, shadow numbers and temporaries.
        // Only membership matters here. Report duplicates in declaration order.
        let mut origins = HashSet::with_capacity(locals.len());
        for (i, d) in locals.iter().enumerate() {
            let name = pretty::local_label(locals, LocalId(i as u32));
            self.span_ok(d.span, format_args!("{item}: local {name}"));
            if !origins.insert(&d.origin) {
                self.err(E_LOCALS, Span::DUMMY, format!("{item}: local {name} repeats the origin of an earlier local"));
            }
            let is_param = i < params.len();
            if exec {
                if let LocalOrigin::Temp(_) = d.origin {
                    if d.mutable || d.ghost || is_param {
                        self.err(E_LOCALS, d.span, format!("{item}: temporary {name} must be an immutable executable non-parameter local"));
                    }
                }
                let mode = mode_of(i);
                if is_param && d.ghost != (mode == Some(ParamMode::Ghost)) {
                    self.err(E_LOCALS, d.span, format!("{item}: parameter {name}: `ghost` flag disagrees with its mode"));
                }
                if is_param && d.mutable {
                    self.err(E_LOCALS, d.span, format!("{item}: parameter {name} is declared mutable"));
                }
                let slice_ok = matches!(mode, Some(ParamMode::Ref) | Some(ParamMode::RefMut));
                let what = || format!("{item}: local {name}");
                self.wf_ty(&d.ty, d.ghost, slice_ok, d.span, &what);
            } else {
                let what = || format!("{item}: local {name}");
                self.wf_ty(&d.ty, true, false, d.span, &what);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Items.

    fn spec_fn(&mut self, id: SpecFnId, f: &'p SpecFn) {
        let item = f.name.to_string();
        self.span_ok(f.span, &item);
        let params: Vec<(LocalId, Option<ParamMode>)> = f.params.iter().map(|l| (*l, None)).collect();
        self.locals_table(&item, &f.locals, &params, false);
        let what = || format!("{item}: result type");
        self.wf_ty(&f.ret, true, false, f.span, &what);
        let mut seen = BTreeSet::new();
        let cx = SpecCx::over(&item, &f.locals, f.params.len(), Access::Params);
        for c in &f.requires {
            self.span_ok(c.span, &item);
            self.spec(&cx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&cx, &c.prop, &Ty::Bool, "requires clause");
            if crate::build::spec_calls(&c.prop, id) {
                self.err(E_CALL_GRAPH, c.span, format!("{item}: a requires clause calls the function itself"));
            }
        }
        for m in &f.decreases {
            self.spec(&cx, m, &mut Vec::new(), &mut seen);
            self.measure_ty(&cx, m);
            if crate::build::spec_calls(m, id) {
                self.err(E_CALL_GRAPH, m.span, format!("{item}: the measure calls the function itself"));
            }
        }
        self.spec(&cx, &f.body, &mut Vec::new(), &mut seen);
        self.expect_ty(&cx, &f.body, &f.ret, "body");
        let calls_self = crate::build::spec_calls(&f.body, id);
        let mut nested = false;
        crate::build::visit_spec(&f.body, &mut |n| {
            if let SpecKind::Call(g, args) = &n.kind {
                if *g == id && args.iter().any(|a| crate::build::spec_calls(a, id)) {
                    nested = true;
                }
            }
        });
        if nested {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: a self-call occurs in the arguments of another self-call (not supported in 0.1: each self-call carries its own termination obligation)"));
        }
        if calls_self != f.recursive {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: `recursive` is {} but the body {} itself", f.recursive, if calls_self { "calls" } else { "does not call" }));
        }
        if f.recursive == f.decreases.is_empty() {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: `decreases` must be present exactly when the spec function is recursive"));
        }
    }

    fn measure_ty(&mut self, cx: &SpecCx, m: &Spec) {
        if !matches!(m.ty, Ty::MathInt | Ty::MathNat) {
            let t = self.ty_s(&m.ty);
            self.spec_err(E_SPEC_TYPING, cx, m, format!("a measure component has type `{t}`, expected int"));
        }
    }

    fn lemma(&mut self, id: LemmaId, l: &'p Lemma) {
        let item = l.name.to_string();
        self.span_ok(l.span, &item);
        let params: Vec<(LocalId, Option<ParamMode>)> = l.params.iter().map(|x| (*x, None)).collect();
        self.locals_table(&item, &l.locals, &params, false);
        let mut seen = BTreeSet::new();
        let cx = SpecCx::over(&item, &l.locals, l.params.len(), Access::Params);
        for c in l.requires.iter().chain(&l.ensures) {
            self.span_ok(c.span, &item);
            self.spec(&cx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&cx, &c.prop, &Ty::Bool, "clause");
        }
        for m in &l.decreases {
            self.spec(&cx, m, &mut Vec::new(), &mut seen);
            self.measure_ty(&cx, m);
        }
        let mut calls_self = false;
        if let Some(body) = &l.body {
            let mut b = Body::new(self, &item, &l.locals, l.params.len(), Vec::new(), None, seen);
            let mut st = vec![false; l.locals.len()];
            for s in st.iter_mut().take(l.params.len()) {
                *s = true;
            }
            b.steps(body, &mut st, &mut Vec::new(), false);
            calls_self = b.lemma_calls.contains(&id);
            check_ghost_sites(self, &item, body);
        }
        if calls_self == l.decreases.is_empty() {
            self.err(E_CALL_GRAPH, l.span, format!("{item}: `decreases` must be present exactly when the lemma calls itself"));
        }
    }

    fn func(&mut self, id: FnId, f: &'p Func) {
        let item = f.name.to_string();
        self.span_ok(f.span, &item);
        for w in f.effects.windows(2) {
            if w[0] >= w[1] {
                self.err(E_EFFECTS, f.span, format!("{item}: effects are not sorted without duplicates"));
            }
        }
        if let Some(e) = f.effects.iter().find(|e| e.is_02()) {
            self.err(E_EFFECTS, f.span, format!("{item}: effect `{}`: not supported in 0.1", e.name()));
        }
        if f.partial {
            self.err(E_PARTIAL, f.span, format!("{item}: `partial`: not supported in 0.1"));
        }
        if let Some(c) = f.requires.iter().chain(&f.ensures).find(|c| c.origin == ClauseOrigin::Intrinsic) {
            self.err(E_INTRINSIC_SCHEMA, c.span, format!("{item}: an `Intrinsic`-origin clause: not supported in 0.1"));
        }
        if f.intrinsic.is_some() {
            // Checked as a whole record by `intrinsic_records`.
            let _ = id;
            return;
        }
        let Some(body) = &f.body else {
            self.err(E_STRUCTURE, f.span, format!("{item}: a function that is not an intrinsic has no body"));
            return;
        };
        let params: Vec<(LocalId, Option<ParamMode>)> = f.params.iter().map(|p| (p.local, Some(p.mode))).collect();
        self.locals_table(&item, &f.locals, &params, true);
        if f.params.len() > f.locals.len() {
            return;
        }
        let what = || format!("{item}: result type");
        if self.wf_ty(&f.ret, false, false, f.span, &what) && matches!(f.ret, Ty::Slice(_)) {
            self.err(E_TYPE_FORMATION, f.span, format!("{item}: returns a slice"));
        }
        if f.test && (!f.params.is_empty() || f.ret != Ty::Unit || !f.requires.is_empty()) {
            self.err(E_STRUCTURE, f.span, format!("{item}: a #[test] function takes no parameters, returns () and has no requires"));
        }
        let mut seen = BTreeSet::new();
        let nparams = f.params.len();
        let cx = SpecCx::over(&item, &f.locals, nparams, Access::Params);
        for c in &f.requires {
            self.span_ok(c.span, &item);
            self.spec(&cx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&cx, &c.prop, &Ty::Bool, "requires clause");
        }
        let mut ecx = cx;
        ecx.old_ok = true;
        ecx.result = if f.ret == Ty::Unit { None } else { Some(&f.ret) };
        for c in &f.ensures {
            self.span_ok(c.span, &item);
            self.spec(&ecx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&ecx, &c.prop, &Ty::Bool, "ensures clause");
        }
        for m in &f.decreases {
            self.spec(&cx, m, &mut Vec::new(), &mut seen);
            self.measure_ty(&cx, m);
        }
        let modes: Vec<Option<ParamMode>> =
            (0..f.locals.len()).map(|i| f.params.get(i).map(|p| p.mode)).collect();
        let inits = prescan(body, f.locals.len());
        let mut b = Body::new(self, &item, &f.locals, nparams, modes, Some((id, f, &inits)), seen);
        b.check_init_sites();
        let mut st = vec![false; f.locals.len()];
        for s in st.iter_mut().take(nparams) {
            *s = true;
        }
        let end = b.block(body, st);
        let calls_self = b.calls_self;
        if end.is_some() {
            self.err(E_EXITS, f.span, format!("{item}: a path through the body completes without `Return` or `Unreachable`"));
        }
        check_sites(self, &item, body);
        if calls_self == f.decreases.is_empty() {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: `decreases` must be present exactly when the function calls itself"));
        }
        if calls_self && f.inline_always {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: a recursive function cannot use #[inline(always)]"));
        }
    }

    fn examples(&mut self) {
        let p = self.p;
        let mut counters: BTreeMap<&str, u32> = BTreeMap::new();
        for e in &p.examples {
            let item = e.name.to_string();
            self.span_ok(e.span, &item);
            let k = counters.entry(e.name.module.as_str()).or_insert(0);
            *k += 1;
            if e.name.name != format!("@example{k}") {
                self.err(E_EXAMPLE, e.span, format!("{item}: example {k} of module {} must be named `@example{k}`", e.name.module));
            }
            let Some(f) = p.fns.get(e.callee.index()) else {
                self.err(E_STRUCTURE, e.span, format!("{item}: callee #{} does not exist", e.callee.0));
                continue;
            };
            if f.intrinsic.is_some() {
                self.err(E_EXAMPLE, e.span, format!("{item}: an example of an intrinsic"));
                continue;
            }
            if e.args.len() != f.params.len() {
                self.err(E_EXAMPLE, e.span, format!("{item}: {} takes {} arguments (ghost included), the example gives {}", f.name, f.params.len(), e.args.len()));
                continue;
            }
            let cx = SpecCx::closed(&item);
            let mut seen = BTreeSet::new();
            for (k, (a, prm)) in e.args.iter().zip(&f.params).enumerate() {
                let Some(d) = f.locals.get(prm.local.index()) else { continue };
                self.spec(&cx, &a.before, &mut Vec::new(), &mut seen);
                let fits = |t: &Ty| -> bool {
                    *t == d.ty || matches!((&d.ty, t), (Ty::Slice(x), Ty::Array(y, _)) if x == y)
                };
                if !fits(&a.before.ty) {
                    let (x, y) = (self.ty_s(&a.before.ty), self.ty_s(&d.ty));
                    self.err(E_EXAMPLE, e.span, format!("{item}: argument {k} has type `{x}`, the parameter `{y}`"));
                }
                match (&a.after, prm.mode) {
                    (Some(after), ParamMode::RefMut) => {
                        self.spec(&cx, after, &mut Vec::new(), &mut seen);
                        if !fits(&after.ty) {
                            let (x, y) = (self.ty_s(&after.ty), self.ty_s(&d.ty));
                            self.err(E_EXAMPLE, e.span, format!("{item}: outcome of argument {k} has type `{x}`, the parameter `{y}`"));
                        }
                    }
                    (None, ParamMode::RefMut) => {
                        self.err(E_EXAMPLE, e.span, format!("{item}: argument {k} is a &mut parameter and needs `before => after`"));
                    }
                    (Some(_), _) => {
                        self.err(E_EXAMPLE, e.span, format!("{item}: argument {k} is not a &mut parameter and cannot have an outcome"));
                    }
                    (None, _) => {}
                }
            }
            match (&e.outcome, f.ret == Ty::Unit) {
                (None, true) => {}
                (Some(o), false) => {
                    self.spec(&cx, o, &mut Vec::new(), &mut seen);
                    self.expect_ty(&cx, o, &f.ret, "example outcome");
                }
                (None, false) => self.err(E_EXAMPLE, e.span, format!("{item}: {} returns a value; the example needs an outcome", f.name)),
                (Some(_), true) => self.err(E_EXAMPLE, e.span, format!("{item}: {} returns (); the outcome must be absent", f.name)),
            }
        }
    }

    fn entry(&mut self, require: bool) {
        let p = self.p;
        match p.entry {
            None => {
                if require {
                    self.err(E_STRUCTURE, Span::DUMMY, "the program has no entry point (a 0.1 program is a binary package with `main::main`)".into());
                }
            }
            Some(id) => match p.fns.get(id.index()) {
                None => self.err(E_STRUCTURE, Span::DUMMY, format!("entry fn #{} does not exist", id.0)),
                Some(f) => {
                    let ok = f.name.module == "main"
                        && f.name.name == "main"
                        && f.params.is_empty()
                        && f.requires.is_empty()
                        && (f.ret == Ty::Unit || f.ret == Ty::Int(IntTy::U8))
                        && f.intrinsic.is_none()
                        && !f.test;
                    if !ok {
                        self.err(E_STRUCTURE, f.span, format!("entry {} must be `main::main` with no parameters, no requires and result () or u8", f.name));
                    }
                }
            },
        }
    }

    fn names(&mut self) {
        let p = self.p;
        let mut types = BTreeSet::new();
        for d in &p.types {
            if !types.insert(d.name().clone()) {
                self.err(E_STRUCTURE, Span::DUMMY, format!("type {} is defined twice", d.name()));
            }
        }
        let mut values = BTreeSet::new();
        let names = p
            .consts
            .iter()
            .map(|c| &c.name)
            .chain(p.spec_fns.iter().map(|f| &f.name))
            .chain(p.lemmas.iter().map(|l| &l.name))
            .chain(p.fns.iter().map(|f| &f.name))
            .chain(p.examples.iter().map(|e| &e.name));
        for n in names {
            if n.module.is_empty() || n.name.is_empty() {
                self.err(E_STRUCTURE, Span::DUMMY, format!("item `{n}` has an empty module or name"));
            }
            if !values.insert(n.clone()) {
                self.err(E_STRUCTURE, Span::DUMMY, format!("item {n} is defined twice"));
            }
        }
    }

    fn call_graphs(&mut self) {
        let p = self.p;
        let fn_edges: Vec<BTreeSet<usize>> = p
            .fns
            .iter()
            .map(|f| {
                let mut out = BTreeSet::new();
                if let Some(b) = &f.body {
                    walk_stmts(b, &mut |s| {
                        if let StmtKind::Call { callee: Callee::Fn(g), .. } = &s.kind {
                            out.insert(g.index());
                        }
                    });
                }
                out
            })
            .collect();
        let names: Vec<String> = p.fns.iter().map(|f| f.name.to_string()).collect();
        self.cycles("function", &fn_edges, &names);

        let lemma_edges: Vec<BTreeSet<usize>> = p
            .lemmas
            .iter()
            .map(|l| {
                let mut out = BTreeSet::new();
                if let Some(b) = &l.body {
                    walk_ghost_steps(b, &mut |g| {
                        if let GhostKind::LemmaCall { lemma, .. } = g {
                            out.insert(lemma.index());
                        }
                    });
                }
                out
            })
            .collect();
        let names: Vec<String> = p.lemmas.iter().map(|l| l.name.to_string()).collect();
        self.cycles("lemma", &lemma_edges, &names);

        let spec_edges: Vec<BTreeSet<usize>> = p
            .spec_fns
            .iter()
            .map(|f| {
                let mut out = BTreeSet::new();
                let mut collect = |e: &Spec| {
                    crate::build::visit_spec(e, &mut |n| {
                        if let SpecKind::Call(g, _) = &n.kind {
                            out.insert(g.index());
                        }
                    })
                };
                for c in &f.requires {
                    collect(&c.prop);
                }
                for m in &f.decreases {
                    collect(m);
                }
                collect(&f.body);
                out
            })
            .collect();
        let names: Vec<String> = p.spec_fns.iter().map(|f| f.name.to_string()).collect();
        self.cycles("spec function", &spec_edges, &names);
    }

    /// Report every cycle of length at least two (self-loops are direct self-recursion).
    fn cycles(&mut self, kind: &str, edges: &[BTreeSet<usize>], names: &[String]) {
        // 0 = unvisited, 1 = on the DFS stack, 2 = done.
        let mut color = vec![0u8; edges.len()];
        for root in 0..edges.len() {
            if color[root] != 0 {
                continue;
            }
            let mut stack: Vec<(usize, Vec<usize>)> = vec![(root, edges[root].iter().copied().collect())];
            let mut path = vec![root];
            color[root] = 1;
            while let Some((node, pending)) = stack.last_mut() {
                let node = *node;
                match pending.pop() {
                    None => {
                        color[node] = 2;
                        stack.pop();
                        path.pop();
                    }
                    Some(next) => {
                        if next == node || next >= edges.len() {
                            continue;
                        }
                        match color[next] {
                            0 => {
                                color[next] = 1;
                                path.push(next);
                                stack.push((next, edges[next].iter().copied().collect()));
                            }
                            1 => {
                                let start = path.iter().position(|x| *x == next).unwrap_or(0);
                                let mut cyc: Vec<&str> = path[start..].iter().map(|i| names[*i].as_str()).collect();
                                cyc.push(names[next].as_str());
                                self.err(E_CALL_GRAPH, Span::DUMMY, format!("{kind} call cycle through more than one item: {}", cyc.join(" -> ")));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
}

fn walk_stmts(b: &[Stmt], f: &mut dyn FnMut(&Stmt)) {
    for s in b {
        f(s);
        match &s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                walk_stmts(then_block, f);
                walk_stmts(else_block, f);
            }
            StmtKind::Switch { arms, .. } => {
                for a in arms {
                    walk_stmts(&a.body, f);
                }
            }
            StmtKind::While { head, body, .. } => {
                walk_stmts(head, f);
                walk_stmts(body, f);
            }
            _ => {}
        }
    }
}

fn walk_ghost_kind(k: &GhostKind, f: &mut dyn FnMut(&GhostKind)) {
    f(k);
    match k {
        GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => walk_ghost_steps(steps, f),
        GhostKind::If { then_steps, else_steps, .. } => {
            walk_ghost_steps(then_steps, f);
            walk_ghost_steps(else_steps, f);
        }
        GhostKind::Match { arms, .. } => {
            for a in arms {
                walk_ghost_steps(&a.steps, f);
            }
        }
        _ => {}
    }
}

fn walk_ghost_steps(steps: &[GhostStmt], f: &mut dyn FnMut(&GhostKind)) {
    for g in steps {
        walk_ghost_kind(&g.kind, f);
    }
}

/// Sites: dense from 0, pre-order (ch. 03 §3.1). Reports the first mismatch only.
fn check_sites(v: &mut V, item: &str, body: &[Stmt]) {
    let mut sites: Vec<(Site, Span)> = Vec::new();
    fn block(b: &[Stmt], out: &mut Vec<(Site, Span)>) {
        for s in b {
            out.push((s.site, s.span));
            match &s.kind {
                StmtKind::If { then_block, else_block, .. } => {
                    block(then_block, out);
                    block(else_block, out);
                }
                StmtKind::Switch { arms, .. } => {
                    for a in arms {
                        block(&a.body, out);
                    }
                }
                StmtKind::While { head, body, .. } => {
                    block(head, out);
                    block(body, out);
                }
                StmtKind::Ghost(k) => ghost_kind_sites(k, out),
                _ => {}
            }
        }
    }
    block(body, &mut sites);
    report_sites(v, item, &sites);
}

fn ghost_kind_sites(k: &GhostKind, out: &mut Vec<(Site, Span)>) {
    let steps = |s: &[GhostStmt], out: &mut Vec<(Site, Span)>| {
        for g in s {
            out.push((g.site, g.span));
            ghost_kind_sites(&g.kind, out);
        }
    };
    match k {
        GhostKind::AssertBy { steps: s, .. } | GhostKind::AssertForall { steps: s, .. } => steps(s, out),
        GhostKind::If { then_steps, else_steps, .. } => {
            steps(then_steps, out);
            steps(else_steps, out);
        }
        GhostKind::Match { arms, .. } => {
            for a in arms {
                steps(&a.steps, out);
            }
        }
        _ => {}
    }
}

fn check_ghost_sites(v: &mut V, item: &str, body: &[GhostStmt]) {
    let mut sites = Vec::new();
    for g in body {
        sites.push((g.site, g.span));
        ghost_kind_sites(&g.kind, &mut sites);
    }
    report_sites(v, item, &sites);
}

fn report_sites(v: &mut V, item: &str, sites: &[(Site, Span)]) {
    for (k, (site, span)) in sites.iter().enumerate() {
        v.span_ok(*span, format_args!("{item}: s{}", site.0));
        if site.0 as usize != k {
            v.err(
                E_SITES,
                *span,
                format!("{item}: statement {k} in pre-order has site s{}; sites must be dense from 0 in pre-order", site.0),
            );
            return;
        }
    }
}

/// How a local is initialized by a statement.
#[derive(Clone, Debug, PartialEq)]
enum InitBy {
    Let,
    BoundsCheck(Place),
    CallDst,
    SwitchBinder,
    GhostLet,
    WholeAssign,
}

fn prescan(body: &[Stmt], nlocals: usize) -> Vec<Vec<InitBy>> {
    let mut out = vec![Vec::new(); nlocals];
    let mut put = |l: LocalId, by: InitBy| {
        if let Some(v) = out.get_mut(l.index()) {
            v.push(by);
        }
    };
    walk_stmts(body, &mut |s| match &s.kind {
        StmtKind::Let { dst, .. } => put(*dst, InitBy::Let),
        StmtKind::BoundsCheck { dst, place, .. } => put(*dst, InitBy::BoundsCheck(place.clone())),
        StmtKind::Call { dst: Some(d), .. } => put(*d, InitBy::CallDst),
        StmtKind::Assign { place, .. } if place.proj.is_empty() => put(place.local, InitBy::WholeAssign),
        StmtKind::Switch { arms, .. } => {
            for a in arms {
                if let Pattern::Some(Some(l)) = &a.pattern {
                    put(*l, InitBy::SwitchBinder);
                }
            }
        }
        StmtKind::Ghost(k) => walk_ghost_kind(k, &mut |g| {
            if let GhostKind::Let { dst, .. } = g {
                put(*dst, InitBy::GhostLet);
            }
        }),
        _ => {}
    });
    out
}

type Init = Vec<bool>;

fn join(a: Option<Init>, b: Option<Init>) -> Option<Init> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.iter().zip(&y).map(|(p, q)| *p && *q).collect()),
    }
}

/// What a call argument does to its root.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Occ {
    Read,
    Move,
    Shared,
    Mut,
}

/// The checker of one item body (an executable function body, or a lemma's proof steps).
struct Body<'a, 'p> {
    v: &'a mut V<'p>,
    item: &'a str,
    locals: &'p [LocalDecl],
    nparams: usize,
    /// Parameter mode per local (`None` for non-parameters and in lemmas).
    modes: Vec<Option<ParamMode>>,
    /// For an executable function: its id, the function and the initializations per local.
    func: Option<(FnId, &'p Func, &'a [Vec<InitBy>])>,
    seen: BTreeSet<u32>,
    /// While positive, diagnostics are suppressed and specifications are not checked (the
    /// fixpoint iterations of loop initialization).
    quiet: u32,
    calls_self: bool,
    lemma_calls: BTreeSet<LemmaId>,
}

impl<'a, 'p> Body<'a, 'p> {
    fn new(
        v: &'a mut V<'p>,
        item: &'a str,
        locals: &'p [LocalDecl],
        nparams: usize,
        modes: Vec<Option<ParamMode>>,
        func: Option<(FnId, &'p Func, &'a [Vec<InitBy>])>,
        seen: BTreeSet<u32>,
    ) -> Self {
        Body { v, item, locals, nparams, modes, func, seen, quiet: 0, calls_self: false, lemma_calls: BTreeSet::new() }
    }

    fn p(&self) -> &'p Program {
        self.v.p
    }

    fn err(&mut self, code: &str, span: Span, msg: String) {
        if self.quiet == 0 {
            let m = format!("{}: {msg}", self.item);
            self.v.err(code, span, m);
        }
    }

    fn serr(&mut self, code: &str, s: &Stmt, msg: String) {
        if self.quiet == 0 {
            let r = pretty::pretty_stmt(self.p(), self.locals, s);
            let m = format!("{}: `{r}`: {msg}", self.item);
            self.v.err(code, s.span, m);
        }
    }

    fn lname(&self, l: LocalId) -> String {
        pretty::local(self.locals, l)
    }

    fn decl(&self, l: LocalId) -> Option<&'p LocalDecl> {
        self.locals.get(l.index())
    }

    fn mode(&self, l: LocalId) -> Option<ParamMode> {
        self.modes.get(l.index()).copied().flatten()
    }

    fn is_init(st: &Init, l: LocalId) -> bool {
        st.get(l.index()).copied().unwrap_or(false)
    }

    fn set_init(st: &mut Init, l: LocalId, v: bool) {
        if let Some(x) = st.get_mut(l.index()) {
            *x = v;
        }
    }

    fn check_init_sites(&mut self) {
        let Some((_, _, inits)) = self.func else { return };
        for (i, by) in inits.iter().enumerate() {
            let name = pretty::local_label(self.locals, LocalId(i as u32));
            if by.len() > 1 {
                if by.contains(&InitBy::CallDst) {
                    self.err(E_LOCALS, Span::DUMMY, format!("call destination {name} is initialized by another statement as well"));
                }
                if by.iter().any(|b| matches!(b, InitBy::BoundsCheck(_))) {
                    self.err(E_BOUNDS, Span::DUMMY, format!("checked index {name} must be assigned by its `BoundsCheck` statement only"));
                }
            }
            if i < self.nparams && by.iter().any(|b| *b != InitBy::WholeAssign) {
                self.err(E_INIT, Span::DUMMY, format!("parameter {name} is the destination of an initialization"));
            }
        }
    }

    fn check_spec(&mut self, e: &Spec, st: &Init, scope: &mut Vec<(BoundId, Ty)>, want: Option<&Ty>, what: &str) {
        if self.quiet > 0 {
            return;
        }
        let mut cx = SpecCx::over(self.item, self.locals, self.nparams, Access::Init(st));
        cx.old_ok = self.func.is_some();
        let mut seen = std::mem::take(&mut self.seen);
        self.v.spec(&cx, e, scope, &mut seen);
        if let Some(t) = want {
            self.v.expect_ty(&cx, e, t, what);
        }
        self.seen = seen;
    }

    // ---------------------------------------------------------------------------------------
    // Executable statements.

    fn block(&mut self, b: &[Stmt], st: Init) -> Option<Init> {
        let mut cur = Some(st);
        for s in b {
            match cur {
                None => {
                    self.serr(E_EXITS, s, "statement follows a statement that never completes normally".into());
                    return None;
                }
                Some(state) => cur = self.stmt(s, state),
            }
        }
        cur
    }

    /// A destination initialized by `s`: exists, executable, not yet definitely initialized.
    fn fresh_dst(&mut self, s: &Stmt, l: LocalId, st: &Init, what: &str) -> Option<Ty> {
        let Some(d) = self.decl(l) else {
            self.serr(E_STRUCTURE, s, format!("{what} local #{} does not exist", l.0));
            return None;
        };
        if d.ghost {
            self.serr(E_GHOST, s, format!("{what} {} is a ghost local", self.lname(l)));
        }
        if Self::is_init(st, l) {
            self.serr(E_INIT, s, format!("{what} {} is already definitely initialized here", self.lname(l)));
        }
        Some(d.ty.clone())
    }

    fn operand(&mut self, s: &Stmt, o: &Operand, st: &mut Init) -> Option<Ty> {
        match o {
            Operand::Copy(l) | Operand::Move(l) => {
                let Some(d) = self.decl(*l) else {
                    self.serr(E_STRUCTURE, s, format!("operand local #{} does not exist", l.0));
                    return None;
                };
                let name = self.lname(*l);
                if d.ghost {
                    self.serr(E_GHOST, s, format!("executable operand {name} is a ghost local"));
                }
                if !Self::is_init(st, *l) {
                    self.serr(E_INIT, s, format!("{name} is used but not definitely initialized (or was moved)"));
                }
                let copy = self.v.is_copy(&d.ty);
                if let Operand::Move(_) = o {
                    if copy {
                        self.serr(E_EXEC_TYPING, s, format!("`Move` of {name}, whose type is Copy"));
                    }
                    if matches!(self.mode(*l), Some(ParamMode::Ref) | Some(ParamMode::RefMut)) {
                        self.serr(E_INIT, s, format!("reference parameter {name} is moved"));
                    }
                    Self::set_init(st, *l, false);
                } else if !copy {
                    self.serr(E_EXEC_TYPING, s, format!("`Copy` of {name}, whose type is not Copy"));
                }
                Some(d.ty.clone())
            }
            Operand::Const(c) => match c {
                ConstVal::Unit => Some(Ty::Unit),
                ConstVal::Bool(_) => Some(Ty::Bool),
                ConstVal::Int { value, ty } => {
                    if ty.is_wide() {
                        self.serr(E_TYPE_FORMATION, s, format!("{ty} constant: 128-bit integers: not supported in 0.1"));
                    }
                    match canonical_decimal(value) {
                        Some(v) if int_in_range(*ty, &v) => {}
                        Some(_) => self.serr(E_EXEC_TYPING, s, format!("constant {value} out of range of {ty}")),
                        None => self.serr(E_EXEC_TYPING, s, format!("constant `{value}` is not a canonical decimal")),
                    }
                    Some(Ty::Int(*ty))
                }
                ConstVal::Bytes(_) => {
                    self.serr(E_INTRINSIC, s, "a byte-string constant outside the argument of print_str".into());
                    None
                }
            },
        }
    }

    fn mismatch(&mut self, s: &Stmt, what: &str, got: &Ty, want: &Ty) {
        if got != want {
            let (a, b) = (self.v.ty_s(got), self.v.ty_s(want));
            self.serr(E_EXEC_TYPING, s, format!("{what} has type `{a}`, expected `{b}`"));
        }
    }

    /// The type of a place; checks indices. Root initialization is the caller's concern.
    fn place_ty(&mut self, s: &Stmt, pl: &Place, st: &Init, allow_index: bool) -> Option<Ty> {
        let Some(d) = self.decl(pl.local) else {
            self.serr(E_STRUCTURE, s, format!("place root #{} does not exist", pl.local.0));
            return None;
        };
        if d.ghost {
            self.serr(E_GHOST, s, format!("place root {} is a ghost local", self.lname(pl.local)));
        }
        let mut cur = d.ty.clone();
        for (k, pr) in pl.proj.iter().enumerate() {
            match pr {
                Proj::Field(i) => {
                    let ft = match &cur {
                        Ty::Struct(id) => self.v.struct_def(*id).and_then(|sd| sd.fields.get(*i as usize)).map(|f| f.ty.clone()),
                        _ => None,
                    };
                    match ft {
                        Some(t) => cur = t,
                        None => {
                            let t = self.v.ty_s(&cur);
                            self.serr(E_EXEC_TYPING, s, format!("field {i} of a value of type `{t}`"));
                            return None;
                        }
                    }
                }
                Proj::Index(l) => {
                    if !allow_index {
                        self.serr(E_LOANS, s, "an element is not a borrowable or measurable place in 0.1".into());
                        return None;
                    }
                    if k + 1 != pl.proj.len() {
                        self.serr(E_EXEC_TYPING, s, "an index projection must be the last projection".into());
                    }
                    let elem = match &cur {
                        Ty::Array(t, _) | Ty::Slice(t) => (**t).clone(),
                        _ => {
                            let t = self.v.ty_s(&cur);
                            self.serr(E_EXEC_TYPING, s, format!("index into a value of type `{t}`"));
                            return None;
                        }
                    };
                    match self.decl(*l) {
                        None => self.serr(E_STRUCTURE, s, format!("index local #{} does not exist", l.0)),
                        Some(ld) => {
                            if ld.ghost {
                                self.serr(E_GHOST, s, format!("index {} is a ghost local", self.lname(*l)));
                            }
                            if ld.ty != Ty::Int(IntTy::Usize) {
                                self.serr(E_EXEC_TYPING, s, format!("index {} is not a usize", self.lname(*l)));
                            }
                            if !Self::is_init(st, *l) {
                                self.serr(E_INIT, s, format!("index {} is not definitely initialized", self.lname(*l)));
                            }
                            let checked = match &self.func {
                                Some((_, _, inits)) => {
                                    let by = &inits[l.index()];
                                    !by.is_empty() && by.iter().all(|b| matches!(b, InitBy::BoundsCheck(p)
                                        if p.local == pl.local && p.proj == pl.proj[..k]))
                                }
                                None => false,
                            };
                            if !checked {
                                let prefix = Place { local: pl.local, proj: pl.proj[..k].to_vec() };
                                let pp = pretty::place(self.p(), self.locals, &prefix);
                                self.serr(E_BOUNDS, s, format!("index {} is not a checked index for `{pp}` (it must be bound only by `BoundsCheck` statements of exactly that place)", self.lname(*l)));
                            }
                        }
                    }
                    cur = elem;
                }
                Proj::Deref => {
                    self.serr(E_EXEC_TYPING, s, "a `Deref` projection: not supported in 0.1".into());
                    return None;
                }
                Proj::Variant(_) => {
                    self.serr(E_VARIANT_PROVENANCE, s, "a `Variant` projection: not supported in 0.1".into());
                    return None;
                }
                Proj::Range(..) => {
                    self.serr(E_RANGE_PROVENANCE, s, "a `Range` projection: not supported in 0.1".into());
                    return None;
                }
            }
        }
        Some(cur)
    }

    fn root_init(&mut self, s: &Stmt, pl: &Place, st: &Init) {
        if self.decl(pl.local).is_some() && !Self::is_init(st, pl.local) {
            let n = self.lname(pl.local);
            self.serr(E_INIT, s, format!("root {n} of the place is not definitely initialized"));
        }
    }

    fn writable(&self, l: LocalId) -> bool {
        match self.mode(l) {
            Some(ParamMode::RefMut) => true,
            Some(_) => false,
            None => self.decl(l).is_some_and(|d| d.mutable && !d.ghost) && l.index() >= self.nparams,
        }
    }

    fn rvalue(&mut self, s: &Stmt, rv: &Rvalue, dst: &Ty, st: &mut Init) {
        let exact_int = |t: &Ty| matches!(t, Ty::Int(_));
        match rv {
            Rvalue::Use(o) => {
                if let Some(t) = self.operand(s, o, st) {
                    self.mismatch(s, "the operand", &t, dst);
                }
            }
            Rvalue::Coerce(o) => {
                if let Some(t) = self.operand(s, o, st) {
                    if !self.v.is_scalar(&t) || !self.v.is_scalar(dst) {
                        self.serr(E_EXEC_TYPING, s, "a coercion between non-scalar types".into());
                    } else if self.v.strip(&t) != self.v.strip(dst) {
                        let (a, b) = (self.v.ty_s(&t), self.v.ty_s(dst));
                        self.serr(E_EXEC_TYPING, s, format!("a coercion from `{a}` to `{b}` changes the base type"));
                    } else if t == *dst {
                        self.serr(E_EXEC_TYPING, s, "a coercion to the same type".into());
                    }
                }
            }
            Rvalue::Unary { op, arg } => {
                if let Some(t) = self.operand(s, arg, st) {
                    match op {
                        UnOp::Neg => {
                            if !matches!(t, Ty::Int(i) if i.signed()) {
                                self.serr(E_EXEC_TYPING, s, "negation of a value that is not a signed machine integer".into());
                            }
                            self.mismatch(s, "the result", dst, &t);
                        }
                        UnOp::Not => {
                            self.mismatch(s, "the operand of `!`", &t, &Ty::Bool);
                            self.mismatch(s, "the result", dst, &Ty::Bool);
                        }
                        UnOp::BitNot => {
                            if !exact_int(&t) {
                                self.serr(E_EXEC_TYPING, s, "bitwise complement of a non-integer".into());
                            }
                            self.mismatch(s, "the result", dst, &t);
                        }
                    }
                }
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let a = self.operand(s, lhs, st);
                let b = self.operand(s, rhs, st);
                let (Some(a), Some(b)) = (a, b) else { return };
                use BinOp::*;
                match op {
                    Add | Sub | Mul | AddWrap | SubWrap | MulWrap | Div | Rem | BitAnd | BitOr | BitXor => {
                        if !exact_int(&a) {
                            self.serr(E_EXEC_TYPING, s, "arithmetic on a value that is not a machine integer (refinements are weakened first)".into());
                        }
                        self.mismatch(s, "the right operand", &b, &a);
                        self.mismatch(s, "the result", dst, &a);
                    }
                    Shl | ShlWrap | Shr => {
                        if !exact_int(&a) {
                            self.serr(E_EXEC_TYPING, s, "shift of a value that is not a machine integer".into());
                        }
                        self.mismatch(s, "the shift amount", &b, &Ty::Int(IntTy::U32));
                        self.mismatch(s, "the result", dst, &a);
                    }
                    Eq | Ne => {
                        self.mismatch(s, "the right operand", &b, &a);
                        if !self.v.is_copy(&a) {
                            self.serr(E_EXEC_TYPING, s, "equality on a non-Copy type".into());
                        }
                        self.mismatch(s, "the result", dst, &Ty::Bool);
                    }
                    Lt | Le | Gt | Ge => {
                        if !exact_int(&a) {
                            self.serr(E_EXEC_TYPING, s, "ordered comparison of a value that is not a machine integer".into());
                        }
                        self.mismatch(s, "the right operand", &b, &a);
                        self.mismatch(s, "the result", dst, &Ty::Bool);
                    }
                }
            }
            Rvalue::Cast { arg, to, .. } => {
                if to.is_wide() {
                    self.serr(E_TYPE_FORMATION, s, format!("cast to {to}: 128-bit integers: not supported in 0.1"));
                }
                if let Some(t) = self.operand(s, arg, st) {
                    if !exact_int(&t) {
                        self.serr(E_EXEC_TYPING, s, "cast of a value that is not a machine integer".into());
                    }
                    self.mismatch(s, "the result", dst, &Ty::Int(*to));
                }
            }
            Rvalue::Load(pl) => {
                self.root_init(s, pl, st);
                if let Some(t) = self.place_ty(s, pl, st, true) {
                    if !self.v.is_copy(&t) {
                        self.serr(E_EXEC_TYPING, s, "`Load` of a non-Copy component (a non-Copy value is read only by moving its whole local)".into());
                    }
                    self.mismatch(s, "the loaded value", &t, dst);
                }
            }
            Rvalue::Len(pl) => {
                self.root_init(s, pl, st);
                if let Some(t) = self.place_ty(s, pl, st, false) {
                    if !matches!(t, Ty::Array(..) | Ty::Slice(_)) {
                        self.serr(E_EXEC_TYPING, s, "`len` of a place that is not an array or slice".into());
                    }
                    self.mismatch(s, "the result", dst, &Ty::Int(IntTy::Usize));
                }
            }
            Rvalue::Struct { ty, fields } => {
                let ftys: Vec<Option<Ty>> = fields.iter().map(|o| self.operand(s, o, st)).collect();
                match self.v.struct_def(*ty) {
                    None => self.serr(E_EXEC_TYPING, s, format!("type #{} is not a struct", ty.0)),
                    Some(sd) => {
                        if sd.fields.len() != fields.len() {
                            self.serr(E_EXEC_TYPING, s, format!("{} has {} fields, given {}", sd.name, sd.fields.len(), fields.len()));
                        } else {
                            for (t, f) in ftys.iter().zip(&sd.fields) {
                                if let Some(t) = t {
                                    self.mismatch(s, &format!("field `{}`", f.name), t, &f.ty);
                                }
                            }
                        }
                        self.mismatch(s, "the result", dst, &Ty::Struct(*ty));
                    }
                }
            }
            Rvalue::Array(xs) => {
                let tys: Vec<Option<Ty>> = xs.iter().map(|o| self.operand(s, o, st)).collect();
                match dst {
                    Ty::Array(e, n) if *n as usize == xs.len() => {
                        for t in tys.iter().flatten() {
                            self.mismatch(s, "an element", t, e);
                        }
                    }
                    _ => self.serr(E_EXEC_TYPING, s, "an array of the wrong length or into a non-array destination".into()),
                }
            }
            Rvalue::Repeat { elem, len } => {
                let t = self.operand(s, elem, st);
                match dst {
                    Ty::Array(e, n) if n == len => {
                        if let Some(t) = t {
                            self.mismatch(s, "the element", &t, e);
                        }
                    }
                    _ => self.serr(E_EXEC_TYPING, s, "a repeat of the wrong length or into a non-array destination".into()),
                }
            }
            Rvalue::Some(o) => {
                let t = self.operand(s, o, st);
                match dst {
                    Ty::Option(e) => {
                        if let Some(t) = t {
                            self.mismatch(s, "the payload", &t, e);
                        }
                    }
                    _ => self.serr(E_EXEC_TYPING, s, "`Some` into a non-Option destination".into()),
                }
            }
            Rvalue::None => {
                if !matches!(dst, Ty::Option(_)) {
                    self.serr(E_EXEC_TYPING, s, "`None` into a non-Option destination".into());
                }
            }
            Rvalue::Variant { fields, .. } if !fields.is_empty() => {
                self.serr(E_EXEC_TYPING, s, "a variant with payload fields: not supported in 0.1".into())
            }
            Rvalue::Tag(_) => self.serr(E_VARIANT_PROVENANCE, s, "`Tag`: not supported in 0.1".into()),
            Rvalue::Unbox(_) => self.serr(E_EXEC_TYPING, s, "`Unbox`: not supported in 0.1".into()),
            Rvalue::Variant { ty, index, .. } => match self.v.enum_def(*ty) {
                None => self.serr(E_EXEC_TYPING, s, format!("type #{} is not an enum", ty.0)),
                Some(ed) => {
                    if *index as usize >= ed.variants.len() {
                        self.serr(E_EXEC_TYPING, s, format!("{} has no variant {index}", ed.name));
                    }
                    self.mismatch(s, "the result", dst, &Ty::Enum(*ty));
                }
            },
        }
    }

    fn stmt(&mut self, s: &Stmt, mut st: Init) -> Option<Init> {
        let p = self.p();
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                let t = self.fresh_dst(s, *dst, &st, "`Let` destination");
                if let Some(t) = t {
                    self.rvalue(s, rv, &t, &mut st);
                }
                Self::set_init(&mut st, *dst, true);
                Some(st)
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                if let Some(t) = self.operand(s, index, &mut st) {
                    self.mismatch(s, "the index", &t, &Ty::Int(IntTy::Usize));
                }
                self.root_init(s, place, &st);
                if let Some(t) = self.place_ty(s, place, &st, false) {
                    if !matches!(t, Ty::Array(..) | Ty::Slice(_)) {
                        self.serr(E_BOUNDS, s, "a bounds check of a place that is not an array or slice".into());
                    }
                }
                if let Some(t) = self.fresh_dst(s, *dst, &st, "checked index") {
                    self.mismatch(s, "the checked index", &t, &Ty::Int(IntTy::Usize));
                    if self.decl(*dst).is_some_and(|d| d.mutable || !matches!(d.origin, LocalOrigin::Temp(_))) {
                        self.serr(E_BOUNDS, s, "the destination of a bounds check must be an immutable temporary".into());
                    }
                }
                Self::set_init(&mut st, *dst, true);
                Some(st)
            }
            StmtKind::Assign { place, src } => {
                let t = self.operand(s, src, &mut st);
                if self.decl(place.local).is_some() && !self.writable(place.local) {
                    let n = self.lname(place.local);
                    self.serr(E_WRITES, s, format!("{n} is not writable (a `mutable` local or a `&mut` parameter)"));
                }
                if place.proj.is_empty() {
                    if let Some(d) = self.decl(place.local) {
                        if matches!(d.ty, Ty::Slice(_)) {
                            self.serr(E_WRITES, s, "a whole slice is assigned".into());
                        }
                        if d.ghost {
                            self.serr(E_GHOST, s, "a ghost local is assigned by an executable statement".into());
                        }
                        if let Some(t) = &t {
                            let dt = d.ty.clone();
                            self.mismatch(s, "the stored value", t, &dt);
                        }
                    }
                    Self::set_init(&mut st, place.local, true);
                } else {
                    self.root_init(s, place, &st);
                    if let (Some(pt), Some(t)) = (self.place_ty(s, place, &st, true), t) {
                        self.mismatch(s, "the stored value", &t, &pt);
                    }
                }
                Some(st)
            }
            StmtKind::Call { dst, callee, args, ghost_args } => self.call(s, *dst, callee, args, ghost_args, st),
            StmtKind::If { cond, then_block, else_block } => {
                if let Some(t) = self.operand(s, cond, &mut st) {
                    self.mismatch(s, "the condition", &t, &Ty::Bool);
                }
                let a = self.block(then_block, st.clone());
                let b = self.block(else_block, st);
                join(a, b)
            }
            StmtKind::Switch { scrutinee, arms } => {
                let Some(t) = self.operand(s, scrutinee, &mut st) else { return Some(st) };
                if self.quiet == 0 {
                    let pats: Vec<Pat> = arms.iter().map(|a| Pat::from(&a.pattern)).collect();
                    let item = format!("{}: `{}`", self.item, pretty::pretty_stmt(p, self.locals, s));
                    self.v.check_arms(&t, &pats, s.span, &item, false);
                }
                let mut out: Option<Init> = None;
                for a in arms {
                    let mut arm = st.clone();
                    if let Pattern::Some(Some(l)) = &a.pattern {
                        if let Some(lt) = self.fresh_dst(s, *l, &arm, "pattern binder") {
                            let payload = match self.v.strip(&t) {
                                Ty::Option(e) => Some((**e).clone()),
                                _ => None,
                            };
                            if let Some(e) = payload {
                                self.mismatch(s, "the payload binder", &lt, &e);
                            }
                        }
                        Self::set_init(&mut arm, *l, true);
                    }
                    let end = self.block(&a.body, arm);
                    out = join(out, end);
                }
                out
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                if decreases.is_empty() {
                    self.serr(E_LOOPS, s, "a loop without `decreases`".into());
                }
                let mut pre = st.clone();
                self.quiet += 1;
                for _ in 0..=self.locals.len() + 1 {
                    let after_head = self.block(head, pre.clone());
                    let back = match after_head {
                        Some(h) => {
                            let mut h = h;
                            let _ = self.operand(s, cond, &mut h);
                            self.block(body, h)
                        }
                        None => None,
                    };
                    let next = match back {
                        Some(b) => pre.iter().zip(&b).map(|(x, y)| *x && *y).collect(),
                        None => pre.clone(),
                    };
                    if next == pre {
                        break;
                    }
                    pre = next;
                }
                self.quiet -= 1;
                for c in invariants {
                    self.check_spec(&c.prop, &pre, &mut Vec::new(), Some(&Ty::Bool), "loop invariant");
                }
                for m in decreases {
                    self.check_spec(m, &pre, &mut Vec::new(), None, "measure");
                    if self.quiet == 0 && !matches!(m.ty, Ty::MathInt | Ty::MathNat) {
                        self.serr(E_SPEC_TYPING, s, "a loop measure component is not an int".into());
                    }
                }
                let Some(mut h) = self.block(head, pre) else {
                    // No normal successor of the head: no condition read, body, back edge or
                    // continuation.
                    if !body.is_empty() || *cond != Operand::Const(ConstVal::Bool(false)) {
                        self.serr(E_LOOPS, s, "the head never completes normally, so the body must be empty and the condition `Const(Bool(false))`".into());
                    }
                    return None;
                };
                if let Some(t) = self.operand(s, cond, &mut h) {
                    self.mismatch(s, "the loop condition", &t, &Ty::Bool);
                }
                let _ = self.block(body, h.clone());
                Some(h)
            }
            StmtKind::Return { value } => {
                let ret = self.func.as_ref().map(|(_, f, _)| f.ret.clone()).unwrap_or(Ty::Unit);
                match value {
                    None => {
                        if ret != Ty::Unit {
                            self.serr(E_EXITS, s, "`Return` without a value in a function that returns a value".into());
                        }
                    }
                    Some(o) => {
                        if ret == Ty::Unit {
                            self.serr(E_EXITS, s, "`Return` with a value in a function that returns ()".into());
                        }
                        if let Some(t) = self.operand(s, o, &mut st) {
                            if ret != Ty::Unit {
                                self.mismatch(s, "the returned value", &t, &ret);
                            }
                        }
                    }
                }
                None
            }
            StmtKind::Unreachable => None,
            StmtKind::Ghost(k) => {
                self.v.span_ok(s.span, self.item);
                self.ghost(k, s.span, &mut st, &mut Vec::new(), true);
                Some(st)
            }
            StmtKind::Break { .. } | StmtKind::Continue { .. } => {
                self.serr(E_LOOP_DEPTH, s, "`Break` and `Continue`: not supported in 0.1".into());
                None
            }
            StmtKind::VariantCheck { .. } => {
                self.serr(E_VARIANT_PROVENANCE, s, "`VariantCheck`: not supported in 0.1".into());
                Some(st)
            }
            StmtKind::RangeCheck { .. } => {
                self.serr(E_RANGE_PROVENANCE, s, "`RangeCheck`: not supported in 0.1".into());
                Some(st)
            }
            StmtKind::Drop { .. } => {
                self.serr(E_DROPS, s, "`Drop`: not supported in 0.1".into());
                Some(st)
            }
            StmtKind::Spawn { .. } | StmtKind::WithLock { .. } => {
                self.serr(E_TASKS, s, "`Spawn` and `WithLock`: not supported in 0.1".into());
                Some(st)
            }
        }
    }

    fn loan(&mut self, s: &Stmt, pl: &Place, pre: &Init, shared: bool, formal: &Ty, k: usize) {
        if pl.proj.iter().any(|x| matches!(x, Proj::Index(_))) {
            self.serr(E_LOANS, s, format!("argument {k}: an element is not a borrowable place in 0.1"));
            return;
        }
        let Some(d) = self.decl(pl.local) else {
            self.serr(E_STRUCTURE, s, format!("argument {k}: root #{} does not exist", pl.local.0));
            return;
        };
        if d.ghost {
            self.serr(E_GHOST, s, format!("argument {k}: a ghost local is lent"));
        }
        if !Self::is_init(pre, pl.local) {
            let n = self.lname(pl.local);
            self.serr(E_INIT, s, format!("argument {k}: lent root {n} is not definitely initialized"));
        }
        if !shared && !self.writable(pl.local) {
            let n = self.lname(pl.local);
            self.serr(E_WRITES, s, format!("argument {k}: {n} is lent `&mut` but is not writable"));
        }
        let Some(t) = self.place_ty(s, pl, pre, false) else { return };
        let array_to_slice = matches!((&t, formal), (Ty::Array(a, _), Ty::Slice(b)) if a == b);
        let ok = t == *formal || array_to_slice || (shared && {
            // A shared loan may weaken a refined scalar to any type along its refinement chain.
            let mut cur = &t;
            let mut found = false;
            for _ in 0..=self.p().types.len() {
                match cur {
                    Ty::Refined(id) => match self.v.def(*id) {
                        Some(TypeDef::Refine(r)) => {
                            cur = &r.base;
                            if cur == formal {
                                found = true;
                                break;
                            }
                        }
                        _ => break,
                    },
                    _ => break,
                }
            }
            found
        });
        if !ok {
            let (a, b) = (self.v.ty_s(&t), self.v.ty_s(formal));
            self.serr(E_LOANS, s, format!("argument {k}: a place of type `{a}` is lent where the referent type is `{b}`{}", if shared { "" } else { " (a `&mut` referent must have exactly the formal type)" }));
        }
    }

    fn call(&mut self, s: &Stmt, dst: Option<LocalId>, callee: &Callee, args: &[Arg], ghost_args: &[Spec], mut st: Init) -> Option<Init> {
        let p = self.p();
        let Callee::Fn(fid) = callee;
        let Some(target) = p.fns.get(fid.index()) else {
            self.serr(E_STRUCTURE, s, format!("callee fn #{} does not exist", fid.0));
            return Some(st);
        };
        let current = self.func.as_ref().map(|(me, f, _)| (*me, *f));
        if let Some((me, f)) = current {
            if me == *fid {
                self.calls_self = true;
            }
            for e in &target.effects {
                if !f.effects.contains(e) {
                    let (fname, e) = (f.name.to_string(), e.name());
                    self.serr(E_EFFECTS, s, format!("calls {} which uses `{e}`, not in the effects of {fname}", target.name));
                }
            }
        }
        if target.intrinsic == Some(Intrinsic::PrintStr) {
            let ok = matches!(args, [Arg::Value(Operand::Const(ConstVal::Bytes(_)))]) && ghost_args.is_empty() && dst.is_none();
            if !ok {
                self.serr(E_INTRINSIC, s, "print_str takes exactly one byte-string constant, no ghost arguments and no destination".into());
            }
            return Some(st);
        }
        let value_params: Vec<&Param> = target.params.iter().filter(|x| x.mode != ParamMode::Ghost).collect();
        let ghost_params: Vec<&Param> = target.params.iter().filter(|x| x.mode == ParamMode::Ghost).collect();
        if args.len() != value_params.len() || ghost_args.len() != ghost_params.len() {
            self.serr(
                E_EXEC_TYPING,
                s,
                format!(
                    "{} takes {} executable and {} ghost arguments, given {} and {}",
                    target.name,
                    value_params.len(),
                    ghost_params.len(),
                    args.len(),
                    ghost_args.len()
                ),
            );
            return Some(st);
        }
        let pre = st.clone();
        let mut occ: Vec<(LocalId, Occ)> = Vec::new();
        for (k, (a, prm)) in args.iter().zip(&value_params).enumerate() {
            let Some(formal) = target.locals.get(prm.local.index()).map(|d| d.ty.clone()) else { continue };
            match (prm.mode, a) {
                (ParamMode::Value, Arg::Value(o)) => {
                    if let Some(t) = self.operand(s, o, &mut st) {
                        self.mismatch(s, &format!("argument {k}"), &t, &formal);
                    }
                    match o {
                        Operand::Copy(l) => occ.push((*l, Occ::Read)),
                        Operand::Move(l) => occ.push((*l, Occ::Move)),
                        Operand::Const(_) => {}
                    }
                }
                (ParamMode::RefMut, Arg::Scratch(n)) => {
                    if *n == 0 || *n > MAX_SCRATCH_BYTES || formal != Ty::Slice(Box::new(Ty::Int(IntTy::U8))) {
                        self.serr(E_STRUCTURE, s, "invalid call-scoped byte workspace".into());
                    }
                    if target.intrinsic.is_some() {
                        self.serr(E_STRUCTURE, s, "scratch workspaces require an ordinary function".into());
                    }
                    if !current.is_some_and(|(_, f)| f.effects.contains(&Effect::Io)) {
                        self.serr(E_EFFECTS, s, "scratch_bytes requires the io effect".into());
                    }
                }
                (ParamMode::Ref, Arg::Shared(pl)) => {
                    self.loan(s, pl, &pre, true, &formal, k);
                    occ.push((pl.local, Occ::Shared));
                }
                (ParamMode::RefMut, Arg::Mut(pl)) => {
                    self.loan(s, pl, &pre, false, &formal, k);
                    occ.push((pl.local, Occ::Mut));
                }
                (_, Arg::Const(n)) => {
                    self.serr(E_LOANS, s, format!("argument {k}: a loan of constant {n}: not supported in 0.1"));
                }
                (mode, _) => {
                    self.serr(E_LOANS, s, format!("argument {k} does not match the parameter mode {mode:?}"));
                }
            }
        }
        for (g, prm) in ghost_args.iter().zip(&ghost_params) {
            if let Some(d) = target.locals.get(prm.local.index()) {
                let t = d.ty.clone();
                self.check_spec(g, &pre, &mut Vec::new(), Some(&t), "ghost argument");
            }
            mentioned_outside_old(g, &mut |l| occ.push((l, Occ::Read)));
        }
        if self.quiet == 0 {
            let mut roots: Vec<LocalId> = occ.iter().map(|(l, _)| *l).collect();
            roots.dedup();
            let mut done = BTreeSet::new();
            for r in roots {
                if !done.insert(r) {
                    continue;
                }
                let kinds: Vec<Occ> = occ.iter().filter(|(l, _)| *l == r).map(|(_, k)| *k).collect();
                if kinds.len() > 1 && kinds.iter().any(|k| matches!(k, Occ::Mut | Occ::Move)) {
                    let n = self.lname(r);
                    self.serr(E_LOANS, s, format!("{n} is lent `&mut` or moved and also occurs elsewhere in the same argument list ({kinds:?})"));
                }
            }
        }
        match (dst, target.ret == Ty::Unit) {
            (Some(d), false) => {
                if let Some(t) = self.fresh_dst(s, d, &st, "call destination") {
                    let rt = target.ret.clone();
                    self.mismatch(s, "the call destination", &t, &rt);
                }
                if let Some(decl) = self.decl(d) {
                    if !matches!(decl.origin, LocalOrigin::Temp(_)) || decl.mutable {
                        let n = self.lname(d);
                        self.serr(E_LOCALS, s, format!("call destination {n} must be a fresh immutable temporary"));
                    }
                }
                if occ.iter().any(|(l, _)| *l == d) {
                    let n = self.lname(d);
                    self.serr(E_LOANS, s, format!("call destination {n} is the root of an argument of the same call"));
                }
                Self::set_init(&mut st, d, true);
            }
            (None, true) => {}
            (Some(_), true) => self.serr(E_EXEC_TYPING, s, format!("{} returns () but the call has a destination", target.name)),
            (None, false) => self.serr(E_EXEC_TYPING, s, format!("{} returns a value but the call has no destination", target.name)),
        }
        Some(st)
    }

    // ---------------------------------------------------------------------------------------
    // Ghost statements (in an executable body, `exec`, or in a lemma body).

    fn steps(&mut self, steps: &[GhostStmt], st: &mut Init, scope: &mut Vec<(BoundId, Ty)>, exec: bool) {
        for g in steps {
            self.v.span_ok(g.span, self.item);
            self.ghost(&g.kind, g.span, st, scope, exec);
        }
    }

    fn ghost(&mut self, k: &GhostKind, span: Span, st: &mut Init, scope: &mut Vec<(BoundId, Ty)>, exec: bool) {
        let p = self.p();
        match k {
            GhostKind::Assert { prop, hint } => {
                self.check_spec(prop, st, scope, Some(&Ty::Bool), "assertion");
                if let Hint::Unfold(fs) = hint {
                    for f in fs {
                        if f.index() >= p.spec_fns.len() {
                            self.err(E_STRUCTURE, span, format!("hint unfolds spec function #{} which does not exist", f.0));
                        }
                    }
                }
            }
            GhostKind::AssertBy { prop, steps } => {
                self.check_spec(prop, st, scope, Some(&Ty::Bool), "assertion");
                let mut inner = st.clone();
                self.steps(steps, &mut inner, scope, exec);
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                let depth = scope.len();
                if self.quiet == 0 {
                    let cx = self.spec_cx_owned(st);
                    let mut seen = std::mem::take(&mut self.seen);
                    for b in binders {
                        self.v.bind(&cx, b, true, scope, &mut seen, prop);
                    }
                    self.seen = seen;
                } else {
                    for b in binders {
                        scope.push((b.id, b.ty.clone()));
                    }
                }
                if let Some(g) = guard {
                    self.check_spec(g, st, scope, Some(&Ty::Bool), "guard");
                }
                self.check_spec(prop, st, scope, Some(&Ty::Bool), "assertion");
                let mut inner = st.clone();
                self.steps(steps, &mut inner, scope, exec);
                scope.truncate(depth);
            }
            GhostKind::Assume { prop } => self.check_spec(prop, st, scope, Some(&Ty::Bool), "assumption"),
            GhostKind::Let { dst, value } => {
                let Some(d) = self.decl(*dst) else {
                    self.err(E_STRUCTURE, span, format!("ghost let destination #{} does not exist", dst.0));
                    return;
                };
                if exec && !d.ghost {
                    let n = self.lname(*dst);
                    self.err(E_GHOST, span, format!("ghost let assigns executable local {n}"));
                }
                if dst.index() < self.nparams {
                    let n = self.lname(*dst);
                    self.err(E_INIT, span, format!("ghost let assigns parameter {n}"));
                }
                if Self::is_init(st, *dst) {
                    let n = self.lname(*dst);
                    self.err(E_INIT, span, format!("ghost let destination {n} is already initialized"));
                }
                let t = d.ty.clone();
                self.check_spec(value, st, scope, Some(&t), "ghost let value");
                Self::set_init(st, *dst, true);
            }
            GhostKind::LemmaCall { lemma, args } => {
                self.lemma_calls.insert(*lemma);
                match p.lemmas.get(lemma.index()) {
                    None => self.err(E_STRUCTURE, span, format!("lemma #{} does not exist", lemma.0)),
                    Some(l) => {
                        if args.len() != l.params.len() {
                            self.err(E_SPEC_TYPING, span, format!("lemma {} takes {} arguments, given {}", l.name, l.params.len(), args.len()));
                        } else {
                            for (a, prm) in args.iter().zip(&l.params) {
                                let t = l.locals.get(prm.index()).map(|d| d.ty.clone());
                                self.check_spec(a, st, scope, t.as_ref(), "lemma argument");
                            }
                        }
                    }
                }
            }
            GhostKind::If { cond, then_steps, else_steps } => {
                self.check_spec(cond, st, scope, Some(&Ty::Bool), "condition");
                let mut a = st.clone();
                self.steps(then_steps, &mut a, scope, exec);
                let mut b = st.clone();
                self.steps(else_steps, &mut b, scope, exec);
                *st = join(Some(a), Some(b)).unwrap_or_default();
            }
            GhostKind::Match { scrutinee, arms } => {
                self.check_spec(scrutinee, st, scope, None, "scrutinee");
                if self.quiet == 0 {
                    let pats: Vec<Pat> = arms.iter().map(|a| Pat::from(&a.pattern)).collect();
                    let item = format!("{}: ghost match", self.item);
                    self.v.check_arms(&scrutinee.ty, &pats, span, &item, true);
                }
                let mut out: Option<Init> = None;
                for a in arms {
                    let depth = scope.len();
                    if let SpecPattern::Some(Some(b)) = &a.pattern {
                        if self.quiet == 0 {
                            let cx = self.spec_cx_owned(st);
                            let mut seen = std::mem::take(&mut self.seen);
                            self.v.spec_pattern(&cx, scrutinee, &a.pattern, scope, &mut seen, scrutinee);
                            self.seen = seen;
                        } else {
                            scope.push((b.id, b.ty.clone()));
                        }
                    }
                    let mut arm = st.clone();
                    self.steps(&a.steps, &mut arm, scope, exec);
                    scope.truncate(depth);
                    out = join(out, Some(arm));
                }
                if let Some(o) = out {
                    *st = o;
                }
            }
        }
    }

    fn spec_cx_owned<'s>(&self, st: &'s Init) -> SpecCx<'s>
    where
        'p: 's,
        'a: 's,
    {
        let mut cx = SpecCx::over(self.item, self.locals, self.nparams, Access::Init(st));
        cx.old_ok = self.func.is_some();
        cx
    }
}

/// Locals mentioned by `e` outside any `old(·)`.
fn mentioned_outside_old(e: &Spec, f: &mut dyn FnMut(LocalId)) {
    match &e.kind {
        SpecKind::Old(_) => {}
        SpecKind::Local(l) => f(*l),
        _ => {
            // Visit direct children only through the generic walker, skipping `Old` subtrees.
            let mut children: Vec<&Spec> = Vec::new();
            collect_children(e, &mut children);
            for c in children {
                mentioned_outside_old(c, f);
            }
        }
    }
}

fn collect_children<'e>(e: &'e Spec, out: &mut Vec<&'e Spec>) {
    match &e.kind {
        SpecKind::Local(_)
        | SpecKind::Bound(_)
        | SpecKind::SelfValue
        | SpecKind::Result
        | SpecKind::Int(_)
        | SpecKind::Bool(_)
        | SpecKind::Unit
        | SpecKind::IntMin(_)
        | SpecKind::IntMax(_)
        | SpecKind::SeqEmpty
        | SpecKind::None
        | SpecKind::MapEmpty
        | SpecKind::SetEmpty => {}
        SpecKind::Variant(_, _, xs) => out.extend(xs.iter()),
        SpecKind::MapDom(a) | SpecKind::SetLen(a) | SpecKind::Tag(a) | SpecKind::Capacity(a) => out.push(a),
        SpecKind::MapRemove(a, b)
        | SpecKind::MapGet(a, b)
        | SpecKind::SetInsert(a, b)
        | SpecKind::SetRemove(a, b)
        | SpecKind::SetContains(a, b) => {
            out.push(a);
            out.push(b);
        }
        SpecKind::MapInsert(a, b, c) => {
            out.push(a);
            out.push(b);
            out.push(c);
        }
        SpecKind::Old(a)
        | SpecKind::Lift(a)
        | SpecKind::Coerce(a)
        | SpecKind::Not(a)
        | SpecKind::Neg(a)
        | SpecKind::Field(a, _)
        | SpecKind::View(a)
        | SpecKind::SeqLen(a)
        | SpecKind::Repeat(a, _)
        | SpecKind::Some(a) => out.push(a),
        SpecKind::Binary(_, a, b) | SpecKind::SeqIndex(a, b) | SpecKind::SeqPush(a, b) | SpecKind::SeqConcat(a, b) => {
            out.push(a);
            out.push(b);
        }
        SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) => {
            out.push(a);
            out.push(b);
            out.push(c);
        }
        SpecKind::Machine(_, _, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => {
            out.extend(xs.iter())
        }
        SpecKind::Match(s, arms) => {
            out.push(s);
            out.extend(arms.iter().map(|a| &a.body));
        }
        SpecKind::Let(b, v, body) => {
            if let Some(r) = &b.range {
                out.push(&r.0);
                out.push(&r.1);
            }
            out.push(v);
            out.push(body);
        }
        SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
            for b in bs {
                if let Some(r) = &b.range {
                    out.push(&r.0);
                    out.push(&r.1);
                }
            }
            out.push(body);
        }
    }
}
