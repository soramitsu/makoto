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
//! [0.2] `E0928` is the single code of the 0.1 profile gate [`require_profile_01`] (module
//! `profile_01`), which refuses every 0.2 construct for consumers that handle only 0.1 Core.
//!
//! [0.2] The range `E0920`–`E0939` holds the well-formedness rules of the 0.2 additions
//! (ch. 03 §6.3), which this validator implements together with the 0.2 extensions of the
//! rules above (type formation, typing of every new node, path-disjoint loans, effects and
//! the call graph). The 0.2 rules accept every valid 0.1 program: what the 0.1 profile
//! refuses at the surface is the front end's concern. Where §6 leaves a choice open, the
//! validator takes the reading recorded in the doc comments below; in particular the
//! `Return` and overwrite rules of `E0923` apply to the types that own storage or are linear
//! (see `V::needs_drop`), so that 0.1 Core, which has no `Drop`, stays valid.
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
use crate::dependencies::visit_components;
use crate::pretty;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, HashSet};

mod profile_01;
pub use profile_01::{first_02_refinement_term, require_profile_01};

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
/// [0.2] A construct outside the 0.1 profile, refused by the gate [`require_profile_01`] that
/// the consumers of Core written for 0.1 call until they handle the 0.2 nodes.
pub const E_PROFILE_01: &str = "E0928";

/// Validate a complete Core program, including that `entry` is the root module's `main`.
/// Core carries no language tag. A program entirely within the 0.1 profile retains
/// the legacy `io` charge for scratch workspaces.
pub fn validate(p: &Program) -> Result<(), Vec<Diagnostic>> {
    run(p, true, None)
}

/// Validate a complete program from 0.2 source. Even when every other construct
/// fits the 0.1 profile, a scratch loan must charge `alloc` (ch. 01 §8.11).
pub fn validate_02(p: &Program) -> Result<(), Vec<Diagnostic>> {
    run(p, true, Some(Effect::Alloc))
}

/// As [`validate`], but `entry` may be absent (partial programs built in tests). When it is
/// present it is checked as in [`validate`].
pub fn validate_partial(p: &Program) -> Result<(), Vec<Diagnostic>> {
    run(p, false, None)
}

/// The structural Copy rule of Core, including refinement bases and enum
/// payloads. A source language may impose stricter ownership rules.
pub fn is_copy(p: &Program, ty: &Ty) -> bool {
    V::new(p).is_copy(ty)
}

/// Does a local of this type need explicit cleanup at return? A linear
/// component requires a real consumer and must never be disposed of by Drop.
pub fn needs_drop(p: &Program, ty: &Ty) -> bool {
    V::new(p).needs_drop(ty)
}

/// Structural linearity, including nested fields and inactive variants.
pub fn is_linear(p: &Program, ty: &Ty) -> bool {
    V::new(p).is_linear(ty)
}

fn run(p: &Program, require_entry: bool, scratch_effect: Option<Effect>) -> Result<(), Vec<Diagnostic>> {
    let mut v = V { scratch_effect, ..V::new(p) };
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
    scratch_effect: Option<Effect>,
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
    example: bool,
    spec_function: bool,
    /// Present only for an embedded heap postcondition (02 §11.1, 04 §9.8).
    heap_post: Option<HeapOp>,
    locals: &'a [LocalDecl],
    nparams: usize,
    access: Access<'a>,
    /// The type of `result`, where it is allowed.
    result: Option<&'a Ty>,
    old_ok: bool,
    inside_old: bool,
    /// The type of `self`, in a refinement predicate.
    self_ty: Option<&'a Ty>,
}

impl<'a> SpecCx<'a> {
    fn closed(item: &'a str) -> Self {
        SpecCx {
            item,
            example: false,
            spec_function: false,
            heap_post: None,
            locals: &[],
            nparams: 0,
            access: Access::Closed,
            result: None,
            old_ok: false,
            inside_old: false,
            self_ty: None,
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
    /// [0.2] A binding pattern on variant `k`.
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
    fn new(p: &'p Program) -> Self {
        Self { p, diags: Vec::new(), scratch_effect: None }
    }

    /// Check for legacy Core only when a scratch loan lacks `alloc`, at most once.
    fn scratch_effect(&mut self, caller: &[Effect]) -> Effect {
        *self.scratch_effect.get_or_insert_with(|| {
            if caller.contains(&Effect::Alloc) || require_profile_01(self.p).is_err() {
                Effect::Alloc
            } else {
                Effect::Io
            }
        })
    }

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

    /// `bool`, an executable integer or a fieldless enum, after refinements.
    fn is_scalar(&self, t: &Ty) -> bool {
        match self.strip(t) {
            Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,
            Ty::Enum(id) => self.enum_def(*id).is_some_and(|e| !e.has_payloads()),
            _ => false,
        }
    }

    /// Whether values of `t` are Copy (ch. 01 §8.3). A refinement is Copy when its base is,
    /// an enum when every payload field is, `Option` and arrays when their element is. The
    /// heap, lock, atomic and task types are never Copy. Specification types are values.
    fn is_copy(&self, ty: &Ty) -> bool {
        // An enum can mention the same payload type in many variants. Finish a
        // named type once per query. Re-entering it before that point is a
        // by-value cycle, even when called before type formation has run.
        enum Step<'a> {
            Check(&'a Ty),
            Finish(&'a Ty),
        }
        let mut complete = std::collections::HashMap::new();
        let mut pending = Vec::new();
        let mut next = Some(Step::Check(ty));
        while let Some(step) = next.take().or_else(|| pending.pop()) {
            let t = match step {
                Step::Finish(t) => {
                    complete.insert(t, true);
                    continue;
                }
                Step::Check(t) => t,
            };
            match t {
                Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint
                | Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => {}
                Ty::Array(e, _) | Ty::Option(e) => next = Some(Step::Check(e)),
                Ty::Struct(id) => {
                    if !self.struct_def(*id).is_some_and(|s| s.copy) {
                        return false;
                    }
                }
                Ty::Enum(id) | Ty::Refined(id) => {
                    // The key includes the tag: a malformed refinement naming
                    // an already checked enum must still be refused.
                    match complete.get(t) {
                        Some(true) => continue,
                        Some(false) => return false,
                        None => {}
                    }
                    complete.insert(t, false);
                    pending.push(Step::Finish(t));
                    match (t, self.def(*id)) {
                        (Ty::Refined(_), Some(TypeDef::Refine(r))) => next = Some(Step::Check(&r.base)),
                        (Ty::Enum(_), Some(TypeDef::Enum(e))) if e.origin != Some(TypeOrigin::FnType) => {
                            pending.extend(e.payloads.iter().flatten().rev().map(Step::Check));
                        }
                        _ => return false,
                    }
                }
                Ty::Slice(_) | Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => return false,
            }
        }
        true
    }

    /// [0.2] Whether `t` is linear (ch. 03 §6.2): `Task(T)`, a struct marked `linear`, or any
    /// type with a linear component (field, payload, element, or the payload of `Option`,
    /// `Box`, `Vec`, `Shared` or `Mutex`, or a refinement's base).
    fn is_linear(&self, t: &Ty) -> bool {
        self.components_any(t, |v, t| match t {
            Ty::Task(_) => true,
            Ty::Struct(id) => v.struct_def(*id).is_some_and(|s| s.linear),
            _ => false,
        })
    }

    /// [0.2] Whether a value of `t` may own storage that a `Drop` releases, or is linear: `t`
    /// has a `Box`, `Vec`, `Shared`, `Mutex`, `Atomic` or `Task` component, or is linear.
    ///
    /// Ch. 03 §6.3 states the `Return` rule for every affine (non-Copy) local. A non-Copy
    /// value without such a component owns nothing, and 0.1 Core (which has no `Drop`) leaves
    /// such values initialised at `Return` (for instance the hasher states of `norito`), so
    /// the rule is applied to these types only, which keeps every 0.1 program valid.
    fn needs_drop(&self, t: &Ty) -> bool {
        self.components_any(t, |v, t| match t {
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => true,
            Ty::Struct(id) => v.struct_def(*id).is_some_and(|s| s.linear),
            _ => false,
        })
    }

    /// Whether `pred` holds of `t` or of a component of `t`, through fields, payloads,
    /// elements, the payloads of the generic types and refinement bases. Cycle-safe.
    fn components_any(&self, ty: &Ty, pred: impl Fn(&Self, &Ty) -> bool) -> bool {
        // Reachability only needs to expand each definition once, including
        // recursive records behind Box or Vec. Inspect each incoming type tag
        // before deduplicating its children, even for malformed Core.
        let mut seen = HashSet::new();
        let mut pending = Vec::new();
        let mut next = Some(ty);
        while let Some(t) = next.take().or_else(|| pending.pop()) {
            if pred(self, t) {
                return true;
            }
            match t {
                Ty::Array(e, _) | Ty::Option(e) | Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e)
                | Ty::Mutex(e) | Ty::Atomic(e) | Ty::Task(e) | Ty::Slice(e) => next = Some(e),
                Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => {
                    if !seen.insert(*id) {
                        continue;
                    }
                    match self.def(*id) {
                        Some(TypeDef::Struct(s)) => pending.extend(s.fields.iter().rev().map(|f| &f.ty)),
                        Some(TypeDef::Enum(e)) => pending.extend(e.payloads.iter().flatten().rev()),
                        Some(TypeDef::Refine(r)) => next = Some(&r.base),
                        None => {}
                    }
                }
                // Scalars, and specification types (which no executable value has).
                Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint
                | Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => {}
            }
        }
        false
    }

    fn contains_handle(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Seq(t) | Ty::MathSet(t) => self.contains_handle(t),
            Ty::MathMap(k, v) => self.contains_handle(k) || self.contains_handle(v),
            _ => self.components_any(ty, |_, t| matches!(t, Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_))),
        }
    }

    /// The payload field types of variant `k` of an enum or `Option` type (after refinements).
    fn payload_of(&self, t: &Ty, k: u32) -> Option<Vec<Ty>> {
        match self.strip(t) {
            Ty::Option(x) => match k {
                0 => Some(Vec::new()),
                1 => Some(vec![(**x).clone()]),
                _ => None,
            },
            Ty::Enum(id) => self.enum_def(*id).filter(|e| (k as usize) < e.variants.len()).map(|e| e.payload(k).to_vec()),
            _ => None,
        }
    }

    /// The number of variants of an enum or `Option` type (after refinements).
    fn variant_count(&self, t: &Ty) -> Option<usize> {
        match self.strip(t) {
            Ty::Option(_) => Some(2),
            Ty::Enum(id) => self.enum_def(*id).map(|e| e.variants.len()),
            _ => None,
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

    /// Type formation. `spec_ok`: the specification types (`int`, `nat`, `Seq`, `Map`, `Set`)
    /// are allowed; `slice_ok`: the type may be a slice (the referent of a reference parameter,
    /// a refinement base, or a specification position).
    ///
    /// [0.2] (ch. 03 §6.3) Fields, elements and payloads of `Option`, `Box`, `Vec`, `Shared`,
    /// `Mutex` and `Task` may have any executable type except a slice; `Atomic(T)` needs an
    /// integer `T` or a refinement of one. In a specification position the payloads of the
    /// executable generic types stay executable; `Seq`, `Map` and `Set` take any type.
    fn wf_ty(&mut self, t: &Ty, spec_ok: bool, slice_ok: bool, span: Span, what: &dyn Fn() -> String) -> bool {
        let bad = |v: &mut Self, msg: &str| {
            let w = what();
            let ts = v.ty_s(t);
            v.err(E_TYPE_FORMATION, span, format!("{w}: type `{ts}`: {msg}"));
            false
        };
        match t {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => true,
            Ty::Array(e, n) => {
                if *n > 65535 {
                    return bad(self, "array length exceeds 65535");
                }
                self.wf_ty(e, false, false, span, what)
            }
            Ty::Slice(e) => {
                if !slice_ok {
                    return bad(self, "a slice occurs only behind a loan (the referent of a reference parameter) or as a refinement base");
                }
                self.wf_ty(e, false, false, span, what)
            }
            // In a specification position an `Option` may carry a specification value (the
            // result of `Map::get`).
            Ty::Option(e) => self.wf_ty(e, spec_ok, false, span, what),
            Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e) | Ty::Mutex(e) | Ty::Task(e) => self.wf_ty(e, false, false, span, what),
            Ty::Atomic(e) => {
                if !self.wf_ty(e, false, false, span, what) {
                    return false;
                }
                if !matches!(self.strip(e), Ty::Int(_)) {
                    return bad(self, "the content of `Atomic` must be an integer type or a refinement of one");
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
                // A refinement of a slice stays behind loans, like the slice.
                if !slice_ok && matches!(self.strip(t), Ty::Slice(_)) {
                    return bad(self, "a refinement of a slice occurs only behind a loan");
                }
                true
            }
            Ty::MathInt | Ty::MathNat => {
                if !spec_ok {
                    return bad(self, "a specification-only type in an executable position");
                }
                true
            }
            Ty::Seq(e) | Ty::MathSet(e) => {
                if !spec_ok {
                    return bad(self, "a specification-only type in an executable position");
                }
                self.wf_ty(e, true, false, span, what)
            }
            Ty::MathMap(k, x) => {
                if !spec_ok {
                    return bad(self, "a specification-only type in an executable position");
                }
                self.wf_ty(k, true, false, span, what) && self.wf_ty(x, true, false, span, what)
            }
        }
    }

    /// The type definitions a value of `t` contains by value, with no `Box` or `Vec` in
    /// between: the edges of the by-value containment graph (ch. 03 §6.3: a type may be
    /// recursive only through `Box` or `Vec`).
    fn by_value_children(&self, t: &Ty, out: &mut Vec<TypeId>) {
        match t {
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => out.push(*id),
            Ty::Array(e, _) | Ty::Option(e) | Ty::Shared(e) | Ty::Mutex(e) | Ty::Atomic(e) | Ty::Task(e) => {
                self.by_value_children(e, out)
            }
            // `Box` and `Vec` hold their content out of line; a slice is never stored.
            Ty::Box(_) | Ty::Vec(_) | Ty::Slice(_) => {}
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => {}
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
                    let mut names = BTreeSet::new();
                    for f in &s.fields {
                        if !names.insert(f.name.as_str()) {
                            self.err(E_TYPE_FORMATION, s.span, format!("struct {name}: duplicate field `{}`", f.name));
                        }
                        let what = || format!("struct {name}, field `{}`", f.name);
                        self.wf_ty(&f.ty, false, false, s.span, &what);
                    }
                    if s.copy && s.linear {
                        self.err(E_TYPE_FORMATION, s.span, format!("struct {name} is both Copy and linear"));
                    }
                    if s.origin == Some(TypeOrigin::FnType) {
                        self.err(E_TYPE_FORMATION, s.span, format!("struct {name}: origin `FnType` belongs to an enum"));
                    }
                }
                TypeDef::Enum(e) => {
                    if e.variants.is_empty() {
                        self.err(E_TYPE_FORMATION, e.span, format!("enum {name} has no variants"));
                    }
                    let mut names = BTreeSet::new();
                    for v in &e.variants {
                        if !names.insert(v.as_str()) {
                            self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: duplicate variant `{v}`"));
                        }
                    }
                    if !e.payloads.is_empty() {
                        // The canonical form: empty when no variant has fields, else one list
                        // per variant.
                        if e.payloads.len() != e.variants.len() {
                            self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: {} payload lists for {} variants", e.payloads.len(), e.variants.len()));
                        } else if !e.has_payloads() {
                            self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: `payloads` must be empty when no variant has fields"));
                        }
                        for (k, fs) in e.payloads.iter().enumerate() {
                            for (j, f) in fs.iter().enumerate() {
                                let what = || format!("enum {name}, variant {k} field {j}");
                                self.wf_ty(f, false, false, e.span, &what);
                            }
                        }
                    }
                    if matches!(e.origin, Some(TypeOrigin::Tuple) | Some(TypeOrigin::Closure)) {
                        self.err(E_TYPE_FORMATION, e.span, format!("enum {name}: origin {:?} belongs to a struct", e.origin.unwrap()));
                    }
                }
                TypeDef::Refine(r) => {
                    let what = || format!("refinement {name}, base type");
                    self.wf_ty(&r.base, false, true, r.span, &what);
                }
            }
        }
        // An alias is invalid even if its chain only leads into a cycle.
        // Visit bases first so each alias can reuse its successor's result.
        let n = p.types.len();
        let alias = |i: usize| {
            let TypeDef::Refine(r) = &p.types[i] else { return None };
            let Ty::Refined(next) = r.base else { return None };
            (next.index() < n).then_some(next.index())
        };
        if (0..n).any(|i| alias(i).is_some()) {
            let mut cyclic = vec![false; n];
            visit_components(n, |i| alias(i).into_iter(), |members| {
                let first = members[0];
                if members.len() > 1 || alias(first).is_some_and(|j| j == first || cyclic[j]) {
                    for &i in members {
                        cyclic[i] = true;
                    }
                }
            });
            for (i, d) in p.types.iter().enumerate() {
                if cyclic[i] {
                    self.err(E_TYPE_FORMATION, Span::DUMMY, format!("refinement {} is cyclic", d.name()));
                }
            }
        }
        if !self.diags.is_empty() {
            return;
        }
        // By-value recursion (no infinite size): no type definition reaches itself through
        // fields, payloads, elements or refinement bases without a `Box` or `Vec` in between.
        let children: Vec<Vec<TypeId>> = p
            .types
            .iter()
            .map(|d| {
                let mut out = Vec::new();
                match d {
                    TypeDef::Struct(s) => s.fields.iter().for_each(|f| self.by_value_children(&f.ty, &mut out)),
                    TypeDef::Enum(e) => e.payloads.iter().flatten().for_each(|f| self.by_value_children(f, &mut out)),
                    TypeDef::Refine(r) => self.by_value_children(&r.base, &mut out),
                }
                out
            })
            .collect();
        // By-value errors name only the members of a cycle, in table order.
        let mut recursive = vec![false; n];
        visit_components(n, |i| children[i].iter().map(|id| id.index()), |members| {
            for &i in members {
                if members.len() > 1 || children[i].contains(&TypeId(i as u32)) {
                    recursive[i] = true;
                }
            }
        });
        for (i, d) in p.types.iter().enumerate() {
            if recursive[i] {
                let kind = match d {
                    TypeDef::Struct(_) => "struct",
                    TypeDef::Enum(_) => "enum",
                    TypeDef::Refine(_) => "refinement",
                };
                self.err(E_TYPE_FORMATION, Span::DUMMY, format!("{kind} {} contains itself by value (recursion only through `Box` or `Vec`)", d.name()));
            }
        }
        if !self.diags.is_empty() {
            return;
        }
        for d in &p.types {
            if let TypeDef::Struct(s) = d {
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
            }
        }
    }

    /// The fixed output records retain their indices. Later records: at most one record of
    /// each input or 0.1 host intrinsic, in its exact 0.1 form; [0.2] the records of the
    /// `Heap` and `Sync` families, of `print_bytes`/`eprint_bytes` and of host operations in
    /// their 0.2 form (ch. 03 §6.2), each matching its schema (`E0925`).
    ///
    /// The 0.2 records follow every user function, in strictly increasing order of name (so
    /// one record per instantiation), and each is called somewhere ("a record exists only if
    /// used"). The 0.1 records keep the placement of the 0.1 front end.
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
        let mut called: BTreeSet<usize> = BTreeSet::new();
        for f in &p.fns {
            if let Some(b) = &f.body {
                walk_stmts(b, &mut |s| {
                    if let StmtKind::Call { callee: Callee::Fn(g), .. } = &s.kind {
                        called.insert(g.index());
                    }
                });
            }
        }
        let mut optional: Vec<Intrinsic> = Vec::new();
        let mut last_02: Option<String> = None;
        for (k, f) in p.fns.iter().enumerate().skip(INTRINSICS.len()) {
            let Some(i) = f.intrinsic else {
                if let Some(prev) = &last_02 {
                    self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({}): a user function follows the 0.2 intrinsic record {prev}; those records come after every user function", f.name));
                }
                continue;
            };
            if INTRINSICS.contains(&i) {
                self.err(E_INTRINSIC, f.span, format!("fns[{k}] ({}) duplicates the fixed record of {i:?}", f.name));
                continue;
            }
            let is_01_form = matches!(i, Intrinsic::ReadByte | Intrinsic::Host(_)) && !i.is_02() && *f == intrinsic_func(i);
            if is_01_form || i == Intrinsic::ReadByte {
                if !is_01_form || optional.contains(&i) {
                    self.err(E_INTRINSIC, f.span, format!("fns[{k}] ({}) is an invalid or duplicate input intrinsic", f.name));
                }
                optional.push(i);
                continue;
            }
            // A 0.2 record.
            let name = f.name.to_string();
            if let Some(prev) = &last_02 {
                if name <= *prev {
                    self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({name}): 0.2 intrinsic records must be in strictly increasing order of name (after {prev})"));
                }
            }
            last_02 = Some(name.clone());
            if !called.contains(&k) {
                self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({name}): the record of an intrinsic that is never called"));
            }
            match i {
                Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::PrintBigInt | Intrinsic::PrintBigUint => {
                    if *f != intrinsic_func(i) {
                        self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({name}) is not the exact record of {i:?} (one parameter, effect io, no contract)"));
                    }
                }
                Intrinsic::Host(op) => {
                    if optional.contains(&i) {
                        self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({name}): a second record of host operation {}", op.name()));
                    }
                    optional.push(i);
                    self.host_record_02(k, f, op);
                }
                Intrinsic::Heap(_) | Intrinsic::Sync(_) => self.family_record(k, f, i),
                _ => self.err(E_INTRINSIC, f.span, format!("fns[{k}] ({name}): unexpected intrinsic {i:?}")),
            }
        }
    }

    /// The shared shape of a 0.2 intrinsic record: `@builtin`, public, not a test, not inline,
    /// no body, not partial, `Span::DUMMY`, no `decreases`, parameters `0..n` in order with no
    /// other locals, each an immutable executable `Source` local with shadow 0, and every
    /// clause of origin `Intrinsic`, typed over the parameters (and `result`, `old` in
    /// `ensures`).
    fn record_shape(&mut self, k: usize, f: &'p Func) -> bool {
        let item = f.name.to_string();
        let mut ok = true;
        let mut bad = |v: &mut Self, msg: String| {
            v.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({item}): {msg}"));
            ok = false;
        };
        if f.name.module != crate::build::INTRINSIC_MODULE {
            bad(self, "an intrinsic record lives in module `@builtin`".into());
        }
        if !f.public || f.test || f.inline_always || f.clear_registers || !f.contract_cases.is_empty() || f.partial || f.body.is_some() || !f.span.is_dummy() || !f.decreases.is_empty() {
            bad(self, "an intrinsic record is public, not a test, not inline, does not clear registers, not partial, has no body, no `decreases` and `Span::DUMMY`".into());
        }
        if f.locals.len() != f.params.len() || f.params.iter().enumerate().any(|(j, prm)| prm.local.index() != j || prm.mode == ParamMode::Ghost) {
            bad(self, "the locals of an intrinsic record are exactly its executable parameters, as locals 0..n in order".into());
        }
        let mut names = BTreeSet::new();
        for d in &f.locals {
            let fine = matches!(&d.origin, LocalOrigin::Source { name, shadow: 0 } if names.insert(name.clone()))
                && !d.ghost
                && !d.mutable
                && d.span.is_dummy();
            if !fine {
                bad(self, "each parameter is an immutable, non-ghost `Source` local with shadow 0, a distinct name and `Span::DUMMY`".into());
                break;
            }
        }
        if let Some(c) = f.requires.iter().chain(&f.ensures).find(|c| c.origin != ClauseOrigin::Intrinsic) {
            let _ = c;
            bad(self, "every clause of an intrinsic record has origin `Intrinsic`".into());
        }
        if !ok || f.params.len() > f.locals.len() {
            return false;
        }
        let mut seen = BTreeSet::new();
        let nparams = f.params.len();
        let cx = SpecCx::over(&item, &f.locals, nparams, Access::Params);
        for c in &f.requires {
            self.spec(&cx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&cx, &c.prop, &Ty::Bool, "requires clause");
        }
        let mut ecx = cx;
        ecx.old_ok = true;
        if let Some(Intrinsic::Heap(op)) = f.intrinsic {
            ecx.heap_post = Some(op);
        }
        ecx.result = if f.ret == Ty::Unit { None } else { Some(&f.ret) };
        for c in &f.ensures {
            self.spec(&ecx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&ecx, &c.prop, &Ty::Bool, "ensures clause");
        }
        ok
    }

    /// A host record in its 0.2 form: the formals and result of the operation's table entry,
    /// charged to its 0.2 effect (none for `os_wipe` and the crypto operations), with its
    /// trusted contract as `Intrinsic`-origin clauses. Parameter names are free.
    fn host_record_02(&mut self, k: usize, f: &'p Func, op: HostOp) {
        let item = f.name.to_string();
        if !self.record_shape(k, f) {
            return;
        }
        let want = crate::build::intrinsic_record(self.p, Intrinsic::Host(op), &[]).expect("a host record");
        let formals_ok = f.params.len() == want.params.len()
            && f.params.iter().zip(&want.params).all(|(a, b)| a.mode == b.mode)
            && f.locals.iter().zip(&want.locals).all(|(a, b)| a.ty == b.ty);
        if f.name != want.name || !formals_ok || f.ret != want.ret || f.effects != want.effects {
            let effects: Vec<&str> = want.effects.iter().map(|e| e.name()).collect();
            self.err(
                E_INTRINSIC_SCHEMA,
                f.span,
                format!("fns[{k}] ({item}): not the 0.2 record of host operation {} (its formals and result from the host table, effects [{}])", op.name(), effects.join(", ")),
            );
        }
    }

    /// The record of one instantiation of a `Heap` or `Sync` family. The type argument is
    /// recovered from the record's types and the whole record compared with the schema at it.
    fn family_record(&mut self, k: usize, f: &'p Func, i: Intrinsic) {
        let p = self.p;
        let item = f.name.to_string();
        if !self.record_shape(k, f) {
            return;
        }
        let (source, nargs, effect, sig_at): (&str, usize, Option<Effect>, Box<dyn Fn(&[Ty]) -> Option<IntrinsicSig>>) = match i {
            Intrinsic::Heap(op) => (op.name(), op.type_params(), op.effect(), Box::new(move |a: &[Ty]| op.signature(a))),
            Intrinsic::Sync(op) => (op.name(), op.type_params(), op.effect(), Box::new(move |a: &[Ty]| op.signature(a))),
            _ => return,
        };
        let matches = |sig: &IntrinsicSig| {
            sig.ret == f.ret
                && sig.params.len() == f.params.len()
                && sig.params.iter().zip(&f.params).zip(&f.locals).all(|((sp, prm), d)| {
                    sp.mode == prm.mode && sp.ty == d.ty && matches!(&d.origin, LocalOrigin::Source { name, .. } if name == sp.name)
                })
        };
        let args: Option<Vec<Ty>> = if nargs == 0 {
            sig_at(&[]).filter(|s| matches(s)).map(|_| Vec::new())
        } else {
            let mut cands: Vec<Ty> = Vec::new();
            fn push_with_inners(t: &Ty, depth: u32, out: &mut Vec<Ty>) {
                if !out.contains(t) {
                    out.push(t.clone());
                }
                if depth == 0 {
                    return;
                }
                match t {
                    Ty::Box(e) | Ty::Vec(e) | Ty::Shared(e) | Ty::Mutex(e) | Ty::Atomic(e) | Ty::Task(e) | Ty::Option(e) | Ty::Slice(e) => {
                        push_with_inners(e, depth - 1, out)
                    }
                    _ => {}
                }
            }
            for d in &f.locals {
                push_with_inners(&d.ty, 2, &mut cands);
            }
            push_with_inners(&f.ret, 2, &mut cands);
            cands.into_iter().find(|c| sig_at(std::slice::from_ref(c)).is_some_and(|s| matches(&s))).map(|c| vec![c])
        };
        let Some(args) = args else {
            self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({item}): the parameters (modes, types, names) and result match no instantiation of `{source}`"));
            return;
        };
        let want_name = names::instance_name_of(p, source, &args);
        if f.name.name != want_name {
            self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({item}): the record of `{want_name}` must be named so"));
        }
        let want_effects: Vec<Effect> = effect.into_iter().collect();
        if f.effects != want_effects {
            let e: Vec<&str> = want_effects.iter().map(|e| e.name()).collect();
            self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({item}): effects must be [{}]", e.join(", ")));
        }
        for (j, d) in f.locals.iter().enumerate() {
            let slice_ok = f.params[j].mode != ParamMode::Value;
            let what = || format!("fns[{k}] ({item}), parameter {j}");
            self.wf_ty(&d.ty, false, slice_ok, f.span, &what);
        }
        let what = || format!("fns[{k}] ({item}), result");
        self.wf_ty(&f.ret, false, false, f.span, &what);
        if let Some(t) = args.first() {
            let ts = self.ty_s(t);
            let what = || format!("fns[{k}] ({item}), type argument");
            if self.wf_ty(t, false, false, f.span, &what) {
                let admissible = match i {
                    Intrinsic::Heap(op) if op.requires_copy() => self.is_copy(t),
                    Intrinsic::Sync(SyncOp::AtomicFetchAddWrap) => matches!(t, Ty::Int(_)),
                    Intrinsic::Sync(op) if op.is_atomic() => matches!(self.strip(t), Ty::Int(_)),
                    // Truncation drops the suffix, failed allocations drop the input, and
                    // detaching drops the task result. None may discard a linear value.
                    Intrinsic::Heap(
                        HeapOp::VecTruncate | HeapOp::BoxTryNew | HeapOp::SharedTryNew,
                    )
                    | Intrinsic::Sync(SyncOp::TaskDetach) => !self.is_linear(t),
                    // Every other family member admits any executable type argument.
                    Intrinsic::Heap(_) | Intrinsic::Sync(_) => true,
                    // Not a family (this function is called for `Heap` and `Sync` records only).
                    Intrinsic::PrintInt
                    | Intrinsic::PrintUint
                    | Intrinsic::PrintBigInt
                    | Intrinsic::PrintBigUint
                    | Intrinsic::PrintBool
                    | Intrinsic::PrintStr
                    | Intrinsic::Println
                    | Intrinsic::ReadByte
                    | Intrinsic::Host(_)
                    | Intrinsic::PrintBytes
                    | Intrinsic::EprintBytes => true,
                };
                if !admissible {
                    self.err(E_INTRINSIC_SCHEMA, f.span, format!("fns[{k}] ({item}): `{ts}` is not an admissible type argument of `{source}`"));
                }
            }
        }
    }

    fn refine_preds(&mut self) {
        let p = self.p;
        for d in &p.types {
            if let TypeDef::Refine(r) = d {
                let item = r.name.to_string();
                let mut cx = SpecCx::closed(&item);
                cx.self_ty = Some(&r.base);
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
                // [0.2] The base may be an aggregate (ch. 02 §11.4): `Coerce` of a literal tree
                // of the base type.
                SpecKind::Coerce(inner) if inner.ty == *self.strip(t) && (leaf(inner) || !self.is_scalar(t)) => {
                    self.literal_tree(inner, self.strip(t))
                }
                _ => Some("a scalar leaf of refined type must be `Coerce` of a literal of the base type".into()),
            },
            Ty::Unit => (!matches!(e.kind, SpecKind::Unit)).then(|| "expected `()`".into()),
            Ty::Bool => (!matches!(e.kind, SpecKind::Bool(_))).then(|| "expected a Boolean literal".into()),
            Ty::Int(_) | Ty::BigInt | Ty::BigUint => (!matches!(e.kind, SpecKind::Int(_))).then(|| "expected an integer literal".into()),
            Ty::Enum(id) => match (&e.kind, self.enum_def(*id)) {
                (SpecKind::Variant(_, k, xs), Some(ed)) if ed.has_payloads() && xs.len() == ed.payload(*k).len() => {
                    xs.iter().zip(ed.payload(*k)).find_map(|(x, ft)| self.literal_tree(x, ft))
                }
                _ => (!unit_variant(e)).then(|| "expected a variant without payload".into()),
            },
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
        if let SpecPattern::Bind { variant, binders } = pat {
            // [0.2] On an enum: one binder slot per payload field of the variant. An `Option`
            // is matched with `Some`/`None` (the canonical spelling).
            let fields = match self.strip(&scrut.ty) {
                Ty::Enum(_) => self.payload_of(&scrut.ty, *variant),
                _ => None,
            };
            let mut n = 0;
            match fields {
                Some(fs) if fs.len() == binders.len() => {
                    for (b, ft) in binders.iter().zip(&fs) {
                        if let Some(b) = b {
                            self.bind(cx, b, false, scope, seen, at);
                            n += 1;
                            if b.ty != *ft {
                                let (a, w) = (self.ty_s(&b.ty), self.ty_s(ft));
                                self.spec_err(E_PATTERNS, cx, at, format!("payload binder `{}` has type `{a}`, the field is `{w}`", b.name));
                            }
                        }
                    }
                }
                _ => {
                    let ts = self.ty_s(&scrut.ty);
                    self.spec_err(E_PATTERNS, cx, at, format!("a binding pattern on variant {variant} with {} slots does not fit a scrutinee of type `{ts}` (an Option is matched with `Some`/`None`)", binders.len()));
                    for b in binders.iter().flatten() {
                        scope.push((b.id, b.ty.clone()));
                        n += 1;
                    }
                }
            }
            return n;
        }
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
                    Ty::MathInt | Ty::BigInt => {}
                    Ty::BigUint if v >= BigInt::from(0) => {}
                    Ty::BigUint => self.spec_err(E_SPEC_TYPING, cx, e, "negative BigUint literal".into()),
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
                    _ => self.spec_err(E_SPEC_TYPING, cx, e, "an integer literal must have type int, nat or an executable integer type".into()),
                },
            },
            SpecKind::Bool(_) => self.expect_ty(cx, e, &Ty::Bool, "boolean literal"),
            SpecKind::Unit => self.expect_ty(cx, e, &Ty::Unit, "unit literal"),
            SpecKind::IntMin(t) | SpecKind::IntMax(t) => self.expect_ty(cx, e, &Ty::Int(*t), "MIN/MAX"),
            SpecKind::Lift(x) => {
                self.spec(cx, x, scope, seen);
                let ok = matches!(self.strip(&x.ty), Ty::Int(_) | Ty::BigInt | Ty::BigUint | Ty::MathNat);
                if !ok {
                    let a = self.ty_s(&x.ty);
                    self.spec_err(E_SPEC_TYPING, cx, e, format!("lifts a `{a}`; only machine integers, BigInt, BigUint, their refinements and nat are lifted"));
                }
                self.expect_ty(cx, e, &Ty::MathInt, "lift");
            }
            SpecKind::Coerce(x) => {
                self.spec(cx, x, scope, seen);
                // In a closed example the Box owner is transparent (02 §11.1).
                // Require the exact payload, including every refinement. Do
                // not relax carrier equality in any other context or direction.
                if cx.example && matches!(&e.ty, Ty::Box(t) if **t == x.ty && !self.contains_handle(t)) {
                    return;
                }
                // [0.2] Refinements of any base, aggregates included (ch. 02 §11.4).
                if self.carrier(&x.ty) != self.carrier(&e.ty) {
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
                        // This is deliberately narrower than carrier equality. Keep
                        // distinct widths, nested owners and refinements distinct.
                        let payload = matches!(cx.heap_post, Some(HeapOp::BoxTryNew | HeapOp::SharedTryNew)) && *op == Eq
                            && matches!(cx.result, Some(Ty::Option(t)) if **t == a.ty)
                            && matches!(a.kind, SpecKind::Bound(_))
                            && matches!(b.kind, SpecKind::Local(LocalId(0)))
                            && matches!(&a.ty, Ty::Box(t) | Ty::Shared(t) if **t == b.ty);
                        if cx.heap_post.is_none() && self.contains_handle(&a.ty) {
                            self.spec_err(E_SPEC_TYPING, cx, e, "cannot compare values containing Mutex, Atomic or Task".into());
                        }
                        if a.ty != b.ty && !payload {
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
            SpecKind::BigBits(op, args) => {
                for a in args {
                    self.spec(cx, a, scope, seen);
                }
                let arity = match op {
                    MachineOp::BitNot => 1,
                    MachineOp::BitAnd | MachineOp::BitOr | MachineOp::BitXor | MachineOp::Shl | MachineOp::Shr => 2,
                    _ => 0,
                };
                if !e.ty.is_big() || (*op == MachineOp::BitNot && e.ty != Ty::BigInt) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "arbitrary-precision bitwise operation at another type".into());
                } else if arity == 0 || args.len() != arity {
                    self.spec_err(E_SPEC_TYPING, cx, e, "invalid arbitrary-precision bitwise operation".into());
                } else {
                    self.expect_ty(cx, &args[0], &e.ty, "bitwise operand");
                    if arity == 2 {
                        let shift = matches!(op, MachineOp::Shl | MachineOp::Shr);
                        self.expect_ty(cx, &args[1], if shift { &Ty::Int(IntTy::U32) } else { &e.ty }, "bitwise operand");
                    }
                }
            }
            SpecKind::Field(x, i) => {
                self.spec(cx, x, scope, seen);
                match self.strip(x.ty.spec_field_base()) {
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
                match self.strip(&x.ty) {
                    Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => {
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
                    Ty::Vec(t) if cx.example || cx.spec_function => {
                        let t = (**t).clone();
                        for x in xs {
                            self.expect_ty(cx, x, &t, "vector literal element");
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
                if cx.self_ty.is_some() && bs.iter().any(|b| b.range.is_none()) {
                    self.spec_err(E_SPEC_CONTEXT, cx, e, "an unbounded quantifier in a refinement predicate".into());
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
            SpecKind::Variant(id, i, xs) => {
                for x in xs {
                    self.spec(cx, x, scope, seen);
                }
                match self.enum_def(*id) {
                    None => self.spec_err(E_SPEC_TYPING, cx, e, "variant of a non-enum type".into()),
                    Some(ed) => {
                        if *i as usize >= ed.variants.len() {
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("{} has no variant {i}", ed.name));
                        } else if ed.payload(*i).len() != xs.len() {
                            self.spec_err(E_SPEC_TYPING, cx, e, format!("variant {i} of {} has {} payload fields, given {}", ed.name, ed.payload(*i).len(), xs.len()));
                        } else {
                            for (x, ft) in xs.iter().zip(ed.payload(*i)) {
                                self.expect_ty(cx, x, ft, "payload field value");
                            }
                        }
                        self.expect_ty(cx, e, &Ty::Enum(*id), "variant");
                    }
                }
            }
            SpecKind::MapEmpty => {
                if !matches!(e.ty, Ty::MathMap(..)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "`Map::empty` of a non-Map type".into());
                }
            }
            SpecKind::SetEmpty => {
                if !matches!(e.ty, Ty::MathSet(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "`Set::empty` of a non-Set type".into());
                }
            }
            SpecKind::MapInsert(..) | SpecKind::MapRemove(..) | SpecKind::MapGet(..) | SpecKind::MapDom(_) => {
                let (m, key, val) = match &e.kind {
                    SpecKind::MapInsert(m, k, v) => (m, Some(k), Some(v)),
                    SpecKind::MapRemove(m, k) | SpecKind::MapGet(m, k) => (m, Some(k), None),
                    SpecKind::MapDom(m) => (m, None, None),
                    _ => unreachable!(),
                };
                self.spec(cx, m, scope, seen);
                for x in key.iter().chain(val.iter()) {
                    self.spec(cx, x, scope, seen);
                }
                let Ty::MathMap(kt, vt) = &m.ty else {
                    self.spec_err(E_SPEC_TYPING, cx, e, "a map operation on a non-Map".into());
                    return;
                };
                let (kt, vt) = ((**kt).clone(), (**vt).clone());
                if let Some(k) = key {
                    self.expect_ty(cx, k, &kt, "map key");
                }
                if let Some(v) = val {
                    self.expect_ty(cx, v, &vt, "map value");
                }
                let want = match &e.kind {
                    SpecKind::MapGet(..) => Ty::Option(Box::new(vt)),
                    SpecKind::MapDom(_) => Ty::MathSet(Box::new(kt)),
                    // `MapInsert` and `MapRemove` (the arm matches the map operations only).
                    _ => m.ty.clone(),
                };
                self.expect_ty(cx, e, &want, "map operation");
            }
            SpecKind::SetInsert(m, x) | SpecKind::SetRemove(m, x) | SpecKind::SetContains(m, x) => {
                self.spec(cx, m, scope, seen);
                self.spec(cx, x, scope, seen);
                let Ty::MathSet(t) = &m.ty else {
                    self.spec_err(E_SPEC_TYPING, cx, e, "a set operation on a non-Set".into());
                    return;
                };
                let t = (**t).clone();
                self.expect_ty(cx, x, &t, "set element");
                let want = if matches!(e.kind, SpecKind::SetContains(..)) { Ty::Bool } else { m.ty.clone() };
                self.expect_ty(cx, e, &want, "set operation");
            }
            SpecKind::SetLen(m) => {
                self.spec(cx, m, scope, seen);
                if !matches!(m.ty, Ty::MathSet(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "`len` of a non-Set".into());
                }
                self.expect_ty(cx, e, &Ty::MathInt, "set length");
            }
            SpecKind::Tag(x) => {
                self.spec(cx, x, scope, seen);
                if self.variant_count(&x.ty).is_none() {
                    self.spec_err(E_SPEC_TYPING, cx, e, "`tag` of a value that is not an enum or Option".into());
                }
                self.expect_ty(cx, e, &Ty::MathInt, "tag");
            }
            SpecKind::Capacity(x) => {
                self.spec(cx, x, scope, seen);
                if !matches!(self.strip(&x.ty), Ty::Vec(_)) {
                    self.spec_err(E_SPEC_TYPING, cx, e, "`capacity` of a non-Vec".into());
                }
                self.expect_ty(cx, e, &Ty::MathInt, "capacity");
            }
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
            Ty::BigInt => Dom::Math(false),
            Ty::BigUint => Dom::Math(true),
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
                // [0.2] A binding pattern covers its variant.
                (Pat::Bind(1), Dom::Option) => "some".to_string(),
                (Pat::Bind(0), Dom::Option) => "none".to_string(),
                (Pat::Bind(i), Dom::Enum(n)) => {
                    if *i as usize >= *n {
                        self.err(E_PATTERNS, span, format!("{item}: arm {k}: no variant {i}"));
                    }
                    format!("v{i}")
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
        let cx = SpecCx { spec_function: true, ..SpecCx::over(&item, &f.locals, f.params.len(), Access::Params) };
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
            let mut st = Init::new(l.locals.len(), l.params.len());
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
        let trait_pre = f.trait_contract.iter().flat_map(|t| &t.requires);
        let trait_post = f.trait_contract.iter().flat_map(|t| &t.ensures);
        if f.intrinsic.is_some() {
            if f.trait_contract.is_some() {
                self.err(E_INTRINSIC_SCHEMA, f.span, format!("{item}: an intrinsic cannot implement a trait contract"));
            }
            // Checked as a whole record by `intrinsic_records`.
            return;
        }
        if let Some(c) = f.requires.iter().chain(&f.ensures).chain(trait_pre.clone()).chain(trait_post.clone())
            .find(|c| c.origin == ClauseOrigin::Intrinsic)
        {
            self.err(E_INTRINSIC_SCHEMA, c.span, format!("{item}: an `Intrinsic`-origin clause outside an intrinsic record"));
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
        for c in f.requires.iter().chain(trait_pre) {
            self.span_ok(c.span, &item);
            self.spec(&cx, &c.prop, &mut Vec::new(), &mut seen);
            self.expect_ty(&cx, &c.prop, &Ty::Bool, "requires clause");
        }
        let mut ecx = cx;
        ecx.old_ok = true;
        ecx.result = if f.ret == Ty::Unit { None } else { Some(&f.ret) };
        for c in f.ensures.iter().chain(trait_post) {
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
        let st = Init::new(f.locals.len(), nparams);
        let end = b.block(body, st);
        let calls_self = b.calls_self;
        if end.is_some() {
            self.err(E_EXITS, f.span, format!("{item}: a path through the body completes without `Return` or `Unreachable`"));
        }
        check_sites(self, &item, body);
        if f.partial {
            // [0.2] A partial function may omit `decreases` on its self-calls (E0926).
            if !calls_self && !f.decreases.is_empty() {
                self.err(E_PARTIAL, f.span, format!("{item}: a partial function that does not call itself has `decreases`"));
            }
        } else if calls_self == f.decreases.is_empty() {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: `decreases` must be present exactly when the function calls itself"));
        }
        if calls_self && f.inline_always {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: a recursive function cannot use #[inline(always)]"));
        }
        // [0.2] D-212: a function whose returns clear registers keeps its own returns.
        if f.clear_registers && f.inline_always {
            self.err(E_CALL_GRAPH, f.span, format!("{item}: #[clear_registers] excludes #[inline(always)]"));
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
            let cx = SpecCx { example: true, ..SpecCx::closed(&item) };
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
                    // [0.2] `Spawn` and `WithLock` callees are edges too (ch. 03 §6.3).
                    walk_stmts(b, &mut |s| match &s.kind {
                        StmtKind::Call { callee: Callee::Fn(g), .. } => {
                            out.insert(g.index());
                        }
                        StmtKind::Spawn { callee, .. } | StmtKind::WithLock { callee, .. } => {
                            out.insert(callee.index());
                        }
                        StmtKind::Let { .. }
                        | StmtKind::BoundsCheck { .. }
                        | StmtKind::Assign { .. }
                        | StmtKind::If { .. }
                        | StmtKind::Switch { .. }
                        | StmtKind::While { .. }
                        | StmtKind::Return { .. }
                        | StmtKind::Unreachable
                        | StmtKind::Ghost(_)
                        | StmtKind::Break { .. }
                        | StmtKind::Continue { .. }
                        | StmtKind::VariantCheck { .. }
                        | StmtKind::RangeCheck { .. }
                        | StmtKind::Drop { .. } => {}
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

        let spec_edges = crate::dependencies::spec_dependencies(p);
        for (i, deps) in spec_edges.iter().enumerate() {
            if deps.contains(&i) {
                let f = &p.spec_fns[i];
                self.err(E_CALL_GRAPH, f.span, format!("{}: cyclic specification dependency outside direct body recursion", f.name));
            }
        }
        let names: Vec<String> = p.spec_fns.iter().map(|f| f.name.to_string()).collect();
        self.cycles("spec function", &spec_edges, &names);

        let predicates = crate::predicate_cycles::predicate_dependencies(p);
        for (i, deps) in predicates.iter().enumerate() {
            if deps.contains(&i) {
                if let TypeDef::Refine(r) = &p.types[i] {
                    self.err(E_CALL_GRAPH, r.span, format!("{}: a coercion re-enters its own refinement predicate", r.name));
                }
            }
        }
        let names: Vec<String> = p.types.iter().map(|t| t.name().to_string()).collect();
        self.cycles("refinement predicate", &predicates, &names);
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
            // No nested executable block (ghost steps are walked by `walk_ghost_kind`).
            StmtKind::Let { .. }
            | StmtKind::BoundsCheck { .. }
            | StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::Return { .. }
            | StmtKind::Unreachable
            | StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. }
            | StmtKind::Ghost(_) => {}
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
                StmtKind::Let { .. }
                | StmtKind::BoundsCheck { .. }
                | StmtKind::Assign { .. }
                | StmtKind::Call { .. }
                | StmtKind::Return { .. }
                | StmtKind::Unreachable
                | StmtKind::Break { .. }
                | StmtKind::Continue { .. }
                | StmtKind::VariantCheck { .. }
                | StmtKind::RangeCheck { .. }
                | StmtKind::Drop { .. }
                | StmtKind::Spawn { .. }
                | StmtKind::WithLock { .. } => {}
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
    /// [0.2] A checked range end of `RangeCheck { place, lo_dst, hi_dst, .. }`.
    RangeEnd(Place, LocalId, LocalId),
    /// The destination of a `Call`, [0.2] `Spawn` or `WithLock`.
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
        StmtKind::RangeCheck { place, lo_dst, hi_dst, .. } => {
            put(*lo_dst, InitBy::RangeEnd(place.clone(), *lo_dst, *hi_dst));
            put(*hi_dst, InitBy::RangeEnd(place.clone(), *lo_dst, *hi_dst));
        }
        StmtKind::Call { dst: Some(d), .. } | StmtKind::Spawn { dst: d, .. } | StmtKind::WithLock { dst: Some(d), .. } => {
            put(*d, InitBy::CallDst)
        }
        StmtKind::Assign { place, .. } if place.proj.is_empty() => put(place.local, InitBy::WholeAssign),
        StmtKind::Switch { arms, .. } => {
            for a in arms {
                match &a.pattern {
                    Pattern::Some(Some(l)) => put(*l, InitBy::SwitchBinder),
                    Pattern::Bind { binds, .. } => binds.iter().flatten().for_each(|l| put(*l, InitBy::SwitchBinder)),
                    Pattern::Some(None) | Pattern::None | Pattern::Variant(_) | Pattern::Int(_) | Pattern::Bool(_) | Pattern::Wildcard => {}
                }
            }
        }
        StmtKind::Ghost(k) => walk_ghost_kind(k, &mut |g| {
            if let GhostKind::Let { dst, .. } = g {
                put(*dst, InitBy::GhostLet);
            }
        }),
        StmtKind::Call { dst: None, .. }
        | StmtKind::WithLock { dst: None, .. }
        | StmtKind::Assign { .. }
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::Return { .. }
        | StmtKind::Unreachable
        | StmtKind::Break { .. }
        | StmtKind::Continue { .. }
        | StmtKind::VariantCheck { .. }
        | StmtKind::Drop { .. } => {}
    });
    out
}

/// Every hole blocks reads and overlapping drops. Only a hole present on
/// every incoming edge allows an owner to be replaced without a destructor.
#[derive(Clone, Debug, PartialEq)]
struct Hole {
    place: Place,
    definite: bool,
}

/// The flow state at a program point: definite initialisation (ch. 03 §3) with the 0.2
/// additions of §6.3. This is the validator's own reading of the drop, linear, variant and
/// range rules; it shares no code with the front end or Ukehi.
#[derive(Clone, Debug, PartialEq, Default)]
struct Init {
    /// Definitely initialised on every path (apart from `holes`).
    whole: Vec<bool>,
    /// [0.2] Some part possibly initialised on some path: the `Return` rule for owning and
    /// linear locals (E0923).
    maybe: Vec<bool>,
    /// [0.2] Sub-places that a `Drop` may have left uninitialised.
    holes: Vec<Hole>,
    /// [0.2] `VariantCheck` facts in force: the place holds the variant (E0920).
    variants: Vec<(Place, u32)>,
    /// [0.2] The checked indices and range ends of a `Vec` whose length has not changed since
    /// the `BoundsCheck` or `RangeCheck` that bound them. A later check of the same `Vec` says
    /// nothing about an index that was checked against an earlier length.
    vec_lens: Vec<(Place, LocalId)>,
}

impl Init {
    fn new(nlocals: usize, nparams: usize) -> Self {
        let v: Vec<bool> = (0..nlocals).map(|i| i < nparams).collect();
        Init { whole: v.clone(), maybe: v, ..Init::default() }
    }

    fn whole(&self, l: LocalId) -> bool {
        self.whole.get(l.index()).copied().unwrap_or(false)
    }

    fn maybe(&self, l: LocalId) -> bool {
        self.maybe.get(l.index()).copied().unwrap_or(false)
    }

    /// Definitely initialised with no dropped part.
    fn full(&self, l: LocalId) -> bool {
        self.whole(l) && !self.holes.iter().any(|h| h.place.local == l)
    }

    /// The fully initialised locals, for specification access.
    fn full_vec(&self) -> Vec<bool> {
        (0..self.whole.len()).map(|i| self.full(LocalId(i as u32))).collect()
    }

    /// Forget everything about local `l` and mark it (un)initialised.
    fn set(&mut self, l: LocalId, init: bool) {
        if let Some(x) = self.whole.get_mut(l.index()) {
            *x = init;
        }
        if let Some(x) = self.maybe.get_mut(l.index()) {
            *x = init;
        }
        self.holes.retain(|h| h.place.local != l);
        self.variants.retain(|(p, _)| p.local != l && !mentions_index(p, l));
        self.vec_lens.retain(|(p, i)| p.local != l && *i != l && !mentions_index(p, l));
    }

    /// The place `q` was overwritten, dropped or lent exclusively: facts about every place
    /// that may be `q` or lie below it no longer hold. With `elements_only`, `q` itself keeps
    /// its length (a `Vec` lent at a slice formal). The elements of a lent range do not.
    fn clobber(&mut self, q: &Place, elements_only: bool) {
        let keeps = elements_only && !matches!(q.proj.last(), Some(Proj::Range(..)));
        let hit = |p: &Place| may_contain(q, p) && !(keeps && p.proj.len() == q.proj.len());
        self.variants.retain(|(p, _)| !hit(p));
        self.vec_lens.retain(|(p, _)| !hit(p));
    }

    /// `i` was bound by a check of `place`, a `Vec`.
    fn measured(&mut self, place: &Place, i: LocalId) {
        self.vec_lens.push((place.clone(), i));
    }

    /// Whether the `Vec` at `place` still has the length against which `i` was checked.
    fn in_length(&self, place: &Place, i: LocalId) -> bool {
        self.vec_lens.iter().any(|(p, k)| p == place && *k == i)
    }

    /// The state where two paths meet.
    fn merge(&self, o: &Init) -> Init {
        let whole: Vec<bool> = self.whole.iter().zip(&o.whole).map(|(a, b)| *a && *b).collect();
        let maybe: Vec<bool> = self.maybe.iter().zip(&o.maybe).map(|(a, b)| *a || *b).collect();
        let mut holes: Vec<Hole> = Vec::new();
        for h in self.holes.iter().chain(&o.holes) {
            if whole.get(h.place.local.index()).copied().unwrap_or(false) && !holes.iter().any(|x| x.place == h.place) {
                // Union for possible holes, intersection for definite holes.
                let definite = h.definite && self.holes.contains(h) && o.holes.contains(h);
                holes.push(Hole { place: h.place.clone(), definite });
            }
        }
        let variants = self.variants.iter().filter(|f| o.variants.contains(f)).cloned().collect();
        let vec_lens = self.vec_lens.iter().filter(|f| o.vec_lens.contains(f)).cloned().collect();
        Init { whole, maybe, holes, variants, vec_lens }
    }
}

fn join(a: Option<Init>, b: Option<Init>) -> Option<Init> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.merge(&y)),
    }
}

/// Whether place `a` is a prefix of, or equal to, place `b`.
fn is_prefix(a: &Place, b: &Place) -> bool {
    a.local == b.local && a.proj.len() <= b.proj.len() && b.proj[..a.proj.len()] == a.proj[..]
}

/// Whether place `b` may be place `a` or lie below it in some run. Two index or range steps of
/// one container may name the same element, whatever locals they use.
fn may_contain(a: &Place, b: &Place) -> bool {
    let apart = |x: &Proj, y: &Proj| x != y && matches!((x, y), (Proj::Field(_), Proj::Field(_)) | (Proj::Variant(_), Proj::Variant(_)));
    a.local == b.local && a.proj.len() <= b.proj.len() && !a.proj.iter().zip(&b.proj).any(|(x, y)| apart(x, y))
}

/// Whether a place uses `l` as an index or range end.
fn mentions_index(p: &Place, l: LocalId) -> bool {
    p.proj.iter().any(|x| match x {
        Proj::Index(i) => *i == l,
        Proj::Range(a, b) => *a == l || *b == l,
        _ => false,
    })
}

/// How two paths of one root relate at the first depth where they differ.
#[derive(Clone, Copy, PartialEq, Debug)]
enum PathRel {
    /// Different roots, fields or variants: never the same memory.
    Disjoint,
    /// Two index or range steps of one container: disjoint only dynamically (the
    /// `disjoint` obligation of ch. 04 §9.3).
    Dynamic,
    /// One path is a prefix of the other (or they are equal).
    Nested,
}

fn path_rel(a: &Place, b: &Place) -> PathRel {
    if a.local != b.local {
        return PathRel::Disjoint;
    }
    for (x, y) in a.proj.iter().zip(&b.proj) {
        if x == y {
            continue;
        }
        return match (x, y) {
            (Proj::Field(_), Proj::Field(_)) | (Proj::Variant(_), Proj::Variant(_)) => PathRel::Disjoint,
            (Proj::Index(_) | Proj::Range(..), Proj::Index(_) | Proj::Range(..)) => PathRel::Dynamic,
            _ => PathRel::Nested,
        };
    }
    PathRel::Nested
}

/// What a call argument does to its root.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Occ {
    Read,
    Move,
    Shared,
    Mut,
}

/// [0.2] An enclosing `While` while its head or body is checked.
struct LoopFrame {
    in_head: bool,
    breaks: Option<Init>,
    conts: Option<Init>,
}

/// The type a place prefix denotes while it is walked: a value, or the payload record of one
/// variant after `Proj::Variant`.
enum Cur {
    Ty(Ty),
    Payload(Vec<Ty>),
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
    /// [0.2] The enclosing loops, innermost last.
    loops: Vec<LoopFrame>,
    /// An upper bound on the rounds of a loop fixpoint.
    fix_cap: usize,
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
        let mut nstmts = 0usize;
        if let Some((_, f, _)) = &func {
            if let Some(b) = &f.body {
                walk_stmts(b, &mut |_| nstmts += 1);
            }
        }
        let fix_cap = 2 * locals.len() + 2 * nstmts + 4;
        Body { v, item, locals, nparams, modes, func, seen, quiet: 0, calls_self: false, lemma_calls: BTreeSet::new(), loops: Vec::new(), fix_cap }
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

    fn pname(&self, pl: &Place) -> String {
        pretty::place(self.p(), self.locals, pl)
    }

    fn decl(&self, l: LocalId) -> Option<&'p LocalDecl> {
        self.locals.get(l.index())
    }

    fn mode(&self, l: LocalId) -> Option<ParamMode> {
        self.modes.get(l.index()).copied().flatten()
    }

    fn is_init(st: &Init, l: LocalId) -> bool {
        st.whole(l)
    }

    fn set_init(st: &mut Init, l: LocalId, v: bool) {
        st.set(l, v);
    }

    /// Whether values of `t` must be released or consumed: the `Return`, overwrite and
    /// re-initialisation rules apply (E0923).
    fn owning(&self, t: &Ty) -> bool {
        self.v.needs_drop(t) || self.v.is_linear(t)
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
                if by.iter().any(|b| matches!(b, InitBy::RangeEnd(..))) {
                    self.err(E_RANGE_PROVENANCE, Span::DUMMY, format!("checked range end {name} must be assigned by its `RangeCheck` statement only"));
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
        let full = st.full_vec();
        let mut cx = SpecCx::over(self.item, self.locals, self.nparams, Access::Init(&full));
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

    /// A destination initialized by `s`: exists, executable, not yet definitely initialized,
    /// and [0.2] not possibly initialised when its type owns storage or is linear.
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
        } else if st.maybe(l) && self.owning(&d.ty) {
            self.serr(E_DROPS, s, format!("{what} {} may still hold a value that owns storage or is linear (a `Drop` is missing on some path)", self.lname(l)));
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
                } else if !st.full(*l) {
                    self.serr(E_INIT, s, format!("{name} is used but a part of it was dropped"));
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
                ConstVal::BigInt { value, unsigned } => {
                    if canonical_decimal(value).is_none() || (*unsigned && value.starts_with('-')) {
                        self.serr(E_EXEC_TYPING, s, format!("invalid arbitrary-precision constant `{value}`"));
                    }
                    Some(Ty::big(*unsigned))
                }
                ConstVal::Int { value, ty } => {
                    match canonical_decimal(value) {
                        Some(v) if int_in_range(*ty, &v) => {}
                        Some(_) => self.serr(E_EXEC_TYPING, s, format!("constant {value} out of range of {ty}")),
                        None => self.serr(E_EXEC_TYPING, s, format!("constant `{value}` is not a canonical decimal")),
                    }
                    Some(Ty::Int(*ty))
                }
                // [0.2] A byte string is the value of a `[u8; N]` (ch. 03 §6.2).
                ConstVal::Bytes(b) if b.len() <= 65535 => Some(Ty::Array(Box::new(Ty::Int(IntTy::U8)), b.len() as u32)),
                ConstVal::Bytes(_) => {
                    self.serr(E_EXEC_TYPING, s, "a byte-string constant longer than 65535 bytes outside the argument of print_str".into());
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

    /// The type of a place, without diagnostics (`None` when ill-typed).
    fn ty_of_place(&self, pl: &Place) -> Option<Ty> {
        let mut cur = Cur::Ty(self.decl(pl.local)?.ty.clone());
        for pr in &pl.proj {
            cur = match (pr, cur) {
                (Proj::Field(i), Cur::Payload(fs)) => Cur::Ty(fs.get(*i as usize)?.clone()),
                (Proj::Field(i), Cur::Ty(t)) => match self.v.strip(&t) {
                    Ty::Struct(id) => Cur::Ty(self.v.struct_def(*id)?.fields.get(*i as usize)?.ty.clone()),
                    _ => return None,
                },
                (Proj::Index(_), Cur::Ty(t)) => match self.v.strip(&t) {
                    Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => Cur::Ty((**e).clone()),
                    _ => return None,
                },
                (Proj::Range(..), Cur::Ty(t)) => match self.v.strip(&t) {
                    Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => Cur::Ty(Ty::Slice(e.clone())),
                    _ => return None,
                },
                (Proj::Deref, Cur::Ty(t)) => match self.v.strip(&t) {
                    Ty::Box(e) | Ty::Shared(e) => Cur::Ty((**e).clone()),
                    _ => return None,
                },
                (Proj::Variant(k), Cur::Ty(t)) => Cur::Payload(self.v.payload_of(&t, *k)?),
                _ => return None,
            };
        }
        match cur {
            Cur::Ty(t) => Some(t),
            Cur::Payload(_) => None,
        }
    }

    /// [0.2] Whether the place passes through a `Deref` of a `Shared` (a read-only path).
    fn through_shared(&self, pl: &Place) -> bool {
        (0..pl.proj.len()).any(|k| {
            pl.proj[k] == Proj::Deref
                && matches!(
                    self.ty_of_place(&Place { local: pl.local, proj: pl.proj[..k].to_vec() }).as_ref().map(|t| self.v.strip(t).clone()),
                    Some(Ty::Shared(_))
                )
        })
    }

    /// The type of a place; checks projections, checked indices and ranges and variant
    /// provenance. Root initialization is the caller's concern.
    fn place_ty(&mut self, s: &Stmt, pl: &Place, st: &Init) -> Option<Ty> {
        let Some(d) = self.decl(pl.local) else {
            self.serr(E_STRUCTURE, s, format!("place root #{} does not exist", pl.local.0));
            return None;
        };
        if d.ghost {
            self.serr(E_GHOST, s, format!("place root {} is a ghost local", self.lname(pl.local)));
        }
        let mut cur = Cur::Ty(d.ty.clone());
        for (k, pr) in pl.proj.iter().enumerate() {
            let prefix = Place { local: pl.local, proj: pl.proj[..k].to_vec() };
            let t = match cur {
                Cur::Payload(fs) => {
                    let Proj::Field(i) = pr else {
                        self.serr(E_EXEC_TYPING, s, "a `Variant` projection must be followed by a `Field` projection".into());
                        return None;
                    };
                    match fs.get(*i as usize) {
                        Some(t) => {
                            cur = Cur::Ty(t.clone());
                            continue;
                        }
                        None => {
                            self.serr(E_EXEC_TYPING, s, format!("payload field {i} does not exist"));
                            return None;
                        }
                    }
                }
                Cur::Ty(t) => t,
            };
            let base = self.v.strip(&t).clone();
            match pr {
                Proj::Field(i) => {
                    let ft = match &base {
                        Ty::Struct(id) => self.v.struct_def(*id).and_then(|sd| sd.fields.get(*i as usize)).map(|f| f.ty.clone()),
                        _ => None,
                    };
                    match ft {
                        Some(t) => cur = Cur::Ty(t),
                        None => {
                            let t = self.v.ty_s(&t);
                            self.serr(E_EXEC_TYPING, s, format!("field {i} of a value of type `{t}`"));
                            return None;
                        }
                    }
                }
                Proj::Index(l) => {
                    let elem = match &base {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => (**e).clone(),
                        _ => {
                            let t = self.v.ty_s(&t);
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
                                    !by.is_empty() && by.iter().all(|b| matches!(b, InitBy::BoundsCheck(p) if *p == prefix))
                                }
                                None => false,
                            };
                            if !checked {
                                let pp = self.pname(&prefix);
                                self.serr(E_BOUNDS, s, format!("index {} is not a checked index for `{pp}` (it must be bound only by `BoundsCheck` statements of exactly that place)", self.lname(*l)));
                            } else if matches!(base, Ty::Vec(_)) && !st.in_length(&prefix, *l) {
                                let pp = self.pname(&prefix);
                                self.serr(E_BOUNDS, s, format!("the length of `{pp}` may have changed since the bounds check of index {}", self.lname(*l)));
                            }
                        }
                    }
                    cur = Cur::Ty(elem);
                }
                Proj::Range(lo, hi) => {
                    let elem = match &base {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => e.clone(),
                        _ => {
                            let t = self.v.ty_s(&t);
                            self.serr(E_RANGE_PROVENANCE, s, format!("a range of a value of type `{t}`"));
                            return None;
                        }
                    };
                    if k + 1 != pl.proj.len() {
                        self.serr(E_RANGE_PROVENANCE, s, "a range projection must be the last projection".into());
                    }
                    for end in [*lo, *hi] {
                        match self.decl(end) {
                            None => {
                                self.serr(E_STRUCTURE, s, format!("range end local #{} does not exist", end.0));
                                return None;
                            }
                            Some(ld) => {
                                if ld.ty != Ty::Int(IntTy::Usize) {
                                    self.serr(E_EXEC_TYPING, s, format!("range end {} is not a usize", self.lname(end)));
                                }
                                if !Self::is_init(st, end) {
                                    self.serr(E_INIT, s, format!("range end {} is not definitely initialized", self.lname(end)));
                                }
                            }
                        }
                    }
                    let checked = match &self.func {
                        Some((_, _, inits)) => [*lo, *hi].iter().all(|e| {
                            let by = &inits[e.index()];
                            !by.is_empty() && by.iter().all(|b| matches!(b, InitBy::RangeEnd(p, a, z) if *p == prefix && a == lo && z == hi))
                        }),
                        None => false,
                    };
                    if !checked {
                        let pp = self.pname(&prefix);
                        self.serr(E_RANGE_PROVENANCE, s, format!("{}..{} are not the checked ends of one `RangeCheck` of exactly `{pp}`", self.lname(*lo), self.lname(*hi)));
                    } else if matches!(base, Ty::Vec(_)) && !(st.in_length(&prefix, *lo) && st.in_length(&prefix, *hi)) {
                        let pp = self.pname(&prefix);
                        self.serr(E_RANGE_PROVENANCE, s, format!("the length of `{pp}` may have changed since its range check"));
                    }
                    cur = Cur::Ty(Ty::Slice(elem));
                }
                Proj::Deref => match &base {
                    Ty::Box(e) | Ty::Shared(e) => cur = Cur::Ty((**e).clone()),
                    _ => {
                        let t = self.v.ty_s(&t);
                        self.serr(E_EXEC_TYPING, s, format!("`Deref` of a value of type `{t}` (only `Box` and `Shared` are dereferenced)"));
                        return None;
                    }
                },
                Proj::Variant(vk) => {
                    let Some(fields) = self.v.payload_of(&t, *vk) else {
                        let t = self.v.ty_s(&t);
                        self.serr(E_VARIANT_PROVENANCE, s, format!("variant {vk} of a value of type `{t}`"));
                        return None;
                    };
                    if !st.variants.contains(&(prefix.clone(), *vk)) {
                        let pp = self.pname(&prefix);
                        self.serr(E_VARIANT_PROVENANCE, s, format!("no `VariantCheck` of `{pp}` for variant {vk} dominates this projection (or the place was written since)"));
                    }
                    if k + 1 == pl.proj.len() {
                        self.serr(E_EXEC_TYPING, s, "a `Variant` projection must be followed by a `Field` projection".into());
                        return None;
                    }
                    cur = Cur::Payload(fields);
                }
            }
        }
        match cur {
            Cur::Ty(t) => Some(t),
            Cur::Payload(_) => None,
        }
    }

    /// A place that is read, lent or dropped: its root is definitely initialised and no part
    /// of it was dropped.
    fn place_init(&mut self, s: &Stmt, pl: &Place, st: &Init, code: &str) {
        if self.decl(pl.local).is_none() {
            return;
        }
        if !Self::is_init(st, pl.local) {
            let n = self.lname(pl.local);
            self.serr(code, s, format!("root {n} of the place is not definitely initialized"));
        } else if let Some(h) = st.holes.iter().map(|h| &h.place).find(|h| path_rel(h, pl) != PathRel::Disjoint) {
            let (a, b) = (self.pname(pl), self.pname(h));
            self.serr(code, s, format!("`{a}` overlaps `{b}`, which was dropped"));
        }
    }

    fn root_init(&mut self, s: &Stmt, pl: &Place, st: &Init) {
        self.place_init(s, pl, st, E_INIT);
    }

    fn writable(&self, l: LocalId) -> bool {
        match self.mode(l) {
            Some(ParamMode::RefMut) => true,
            Some(_) => false,
            None => self.decl(l).is_some_and(|d| d.mutable && !d.ghost) && l.index() >= self.nparams,
        }
    }

    /// [0.2] Merge holes that cover every field of a struct into one hole, and a hole at the
    /// root into an uninitialised local. If any component was only possibly
    /// dropped, the aggregate may still own storage on a different path.
    /// Even when all fields are gone, a declared linear wrapper still requires a move.
    fn normalise_holes(&self, st: &mut Init, l: LocalId) {
        loop {
            if let Some(root) = st.holes.iter().find(|h| h.place.local == l && h.place.proj.is_empty()) {
                let may_own = !root.definite;
                st.set(l, false);
                if let Some(maybe) = st.maybe.get_mut(l.index()) {
                    *maybe = may_own;
                }
                return;
            }
            let mut merged = None;
            for h in st.holes.iter().map(|h| &h.place).filter(|h| h.local == l) {
                let Some((Proj::Field(_), parent)) = h.proj.split_last() else { continue };
                let parent = Place { local: l, proj: parent.to_vec() };
                let Some(sd) = (match self.ty_of_place(&parent).as_ref().map(|t| self.v.strip(t)) {
                    Some(Ty::Struct(id)) => self.v.struct_def(*id),
                    _ => None,
                }) else {
                    continue;
                };
                let n = sd.fields.len();
                let mut definite = !sd.linear;
                let all = n > 0
                    && (0..n as u32).all(|i| {
                        let mut f = parent.clone();
                        f.proj.push(Proj::Field(i));
                        let Some(child) = st.holes.iter().find(|h| h.place == f) else { return false };
                        definite &= child.definite;
                        true
                    });
                if all {
                    merged = Some(Hole { place: parent, definite });
                    break;
                }
            }
            match merged {
                Some(parent) => {
                    st.holes.retain(|h| !is_prefix(&parent.place, &h.place));
                    st.holes.push(parent);
                }
                None => return,
            }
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
                // [0.2] Refinements of any base, aggregates included (ch. 02 §11.4).
                if let Some(t) = self.operand(s, o, st) {
                    let big_cast = dst.is_big() && (exact_int(&t) || t.is_big());
                    if !big_cast && self.v.strip(&t) != self.v.strip(dst) {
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
                            if t != Ty::BigInt && !matches!(t, Ty::Int(i) if i.signed()) {
                                self.serr(E_EXEC_TYPING, s, "negation requires a signed machine integer or BigInt".into());
                            }
                            self.mismatch(s, "the result", dst, &t);
                        }
                        UnOp::Not => {
                            self.mismatch(s, "the operand of `!`", &t, &Ty::Bool);
                            self.mismatch(s, "the result", dst, &Ty::Bool);
                        }
                        UnOp::BitNot => {
                            // A complement of a nonnegative value is negative without a width.
                            if !exact_int(&t) && t != Ty::BigInt {
                                self.serr(E_EXEC_TYPING, s, "bitwise complement of a non-integer or BigUint".into());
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
                        if !exact_int(&a) && !(a.is_big() && !matches!(op, AddWrap | SubWrap | MulWrap)) {
                            self.serr(E_EXEC_TYPING, s, "invalid arithmetic on this operand type (refinements are weakened first)".into());
                        }
                        self.mismatch(s, "the right operand", &b, &a);
                        self.mismatch(s, "the result", dst, &a);
                    }
                    Shl | ShlWrap | Shr => {
                        if !exact_int(&a) && !(a.is_big() && *op != ShlWrap) {
                            self.serr(E_EXEC_TYPING, s, "shift of a value that is not an integer, or a wrapping shift of a big integer".into());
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
                        if !exact_int(&a) && !a.is_big() {
                            self.serr(E_EXEC_TYPING, s, "ordered comparison of a value that is not an executable integer".into());
                        }
                        self.mismatch(s, "the right operand", &b, &a);
                        self.mismatch(s, "the result", dst, &Ty::Bool);
                    }
                }
            }
            Rvalue::Cast { arg, to, wrapping } => {
                if let Some(t) = self.operand(s, arg, st) {
                    if t.is_big() && *wrapping {
                        self.serr(E_EXEC_TYPING, s, "wrapping cast of an arbitrary-precision integer".into());
                    } else if !exact_int(&t) && !t.is_big() {
                        self.serr(E_EXEC_TYPING, s, "cast of a value that is not an executable integer".into());
                    }
                    self.mismatch(s, "the result", dst, &Ty::Int(*to));
                }
            }
            Rvalue::Load(pl) => {
                self.root_init(s, pl, st);
                if let Some(t) = self.place_ty(s, pl, st) {
                    if !self.v.is_copy(&t) {
                        self.serr(E_EXEC_TYPING, s, "`Load` of a non-Copy component (a non-Copy value is read only by moving its whole local)".into());
                    }
                    self.mismatch(s, "the loaded value", &t, dst);
                }
            }
            Rvalue::Len(pl) => {
                self.root_init(s, pl, st);
                if let Some(t) = self.place_ty(s, pl, st) {
                    if !matches!(self.v.strip(&t), Ty::Array(..) | Ty::Slice(_) | Ty::Vec(_)) {
                        self.serr(E_EXEC_TYPING, s, "`len` of a place that is not an array, slice or Vec".into());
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
                            // A repeated element is copied `len` times.
                            if *len != 1 && !self.v.is_copy(&t) {
                                self.serr(E_EXEC_TYPING, s, "a repeat of a non-Copy element".into());
                            }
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
            Rvalue::Variant { ty, index, fields } => {
                let ftys: Vec<Option<Ty>> = fields.iter().map(|o| self.operand(s, o, st)).collect();
                match self.v.enum_def(*ty) {
                    None => self.serr(E_EXEC_TYPING, s, format!("type #{} is not an enum", ty.0)),
                    Some(ed) => {
                        if *index as usize >= ed.variants.len() {
                            self.serr(E_EXEC_TYPING, s, format!("{} has no variant {index}", ed.name));
                        } else if ed.payload(*index).len() != fields.len() {
                            self.serr(E_EXEC_TYPING, s, format!("variant {index} of {} has {} payload fields, given {}", ed.name, ed.payload(*index).len(), fields.len()));
                        } else {
                            for (j, (t, ft)) in ftys.iter().zip(ed.payload(*index)).enumerate() {
                                if let Some(t) = t {
                                    self.mismatch(s, &format!("payload field {j}"), t, ft);
                                }
                            }
                        }
                        self.mismatch(s, "the result", dst, &Ty::Enum(*ty));
                    }
                }
            }
            Rvalue::Tag(pl) => {
                self.root_init(s, pl, st);
                if let Some(t) = self.place_ty(s, pl, st) {
                    if self.v.variant_count(&t).is_none() {
                        let ts = self.v.ty_s(&t);
                        self.serr(E_VARIANT_PROVENANCE, s, format!("`Tag` of a place of type `{ts}`, which is not an enum or Option"));
                    }
                }
                self.mismatch(s, "the tag", dst, &Ty::Int(IntTy::U32));
            }
            Rvalue::Unpack(o) => {
                if !matches!(o, Operand::Move(_)) {
                    self.serr(E_EXEC_TYPING, s, "`Unpack` takes a moved struct operand".into());
                }
                if let Some(t) = self.operand(s, o, st) {
                    let field = match t {
                        Ty::Struct(id) => self.v.struct_def(id)
                            .filter(|d| d.linear && d.fields.len() == 1)
                            .map(|d| d.fields[0].ty.clone()),
                        _ => None,
                    };
                    if let Some(field) = field {
                        self.mismatch(s, "the unpacked field", &field, dst);
                    } else {
                        self.serr(E_EXEC_TYPING, s, "`Unpack` requires a linear struct with exactly one field".into());
                    }
                }
            }
            Rvalue::Unbox(o) => {
                if !matches!(o, Operand::Move(_)) {
                    self.serr(E_EXEC_TYPING, s, "`Unbox` takes a moved `Box` operand".into());
                }
                if let Some(t) = self.operand(s, o, st) {
                    match &t {
                        Ty::Box(inner) => {
                            let inner = (**inner).clone();
                            self.mismatch(s, "the unboxed value", &inner, dst);
                        }
                        _ => {
                            let ts = self.v.ty_s(&t);
                            self.serr(E_EXEC_TYPING, s, format!("`Unbox` of a value of type `{ts}`"));
                        }
                    }
                }
            }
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
                let mut vec = false;
                if let Some(t) = self.place_ty(s, place, &st) {
                    match self.v.strip(&t) {
                        Ty::Array(..) | Ty::Slice(_) => {}
                        Ty::Vec(_) => vec = true,
                        _ => self.serr(E_BOUNDS, s, "a bounds check of a place that is not an array, slice or Vec".into()),
                    }
                }
                if let Some(t) = self.fresh_dst(s, *dst, &st, "checked index") {
                    self.mismatch(s, "the checked index", &t, &Ty::Int(IntTy::Usize));
                    if self.decl(*dst).is_some_and(|d| d.mutable || !matches!(d.origin, LocalOrigin::Temp(_))) {
                        self.serr(E_BOUNDS, s, "the destination of a bounds check must be an immutable temporary".into());
                    }
                }
                Self::set_init(&mut st, *dst, true);
                if vec {
                    st.measured(place, *dst);
                }
                Some(st)
            }
            StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                for o in [lo, hi] {
                    if let Some(t) = self.operand(s, o, &mut st) {
                        self.mismatch(s, "a range end", &t, &Ty::Int(IntTy::Usize));
                    }
                }
                self.root_init(s, place, &st);
                let mut vec = false;
                if let Some(t) = self.place_ty(s, place, &st) {
                    match self.v.strip(&t) {
                        Ty::Array(..) | Ty::Slice(_) => {}
                        Ty::Vec(_) => vec = true,
                        _ => self.serr(E_RANGE_PROVENANCE, s, "a range check of a place that is not an array, slice or Vec".into()),
                    }
                }
                if lo_dst == hi_dst {
                    self.serr(E_RANGE_PROVENANCE, s, "the two checked range ends are one local".into());
                }
                for d in [*lo_dst, *hi_dst] {
                    if let Some(t) = self.fresh_dst(s, d, &st, "checked range end") {
                        self.mismatch(s, "a checked range end", &t, &Ty::Int(IntTy::Usize));
                        if self.decl(d).is_some_and(|x| x.mutable || !matches!(x.origin, LocalOrigin::Temp(_))) {
                            self.serr(E_RANGE_PROVENANCE, s, "the destinations of a range check must be immutable temporaries".into());
                        }
                    }
                    Self::set_init(&mut st, d, true);
                }
                if vec {
                    st.measured(place, *lo_dst);
                    st.measured(place, *hi_dst);
                }
                Some(st)
            }
            StmtKind::Assign { place, src } => {
                let t = self.operand(s, src, &mut st);
                if self.decl(place.local).is_some() && !self.writable(place.local) {
                    let n = self.lname(place.local);
                    self.serr(E_WRITES, s, format!("{n} is not writable (a `mutable` local or a `&mut` parameter)"));
                }
                if self.through_shared(place) {
                    self.serr(E_SHARED_WRITE, s, "an assignment through a `Deref` of `Shared` (shared values are read-only)".into());
                }
                if place.proj.is_empty() {
                    if let Some(d) = self.decl(place.local) {
                        if matches!(self.v.strip(&d.ty), Ty::Slice(_)) {
                            self.serr(E_WRITES, s, "a whole slice is assigned".into());
                        }
                        if d.ghost {
                            self.serr(E_GHOST, s, "a ghost local is assigned by an executable statement".into());
                        }
                        if let Some(t) = &t {
                            let dt = d.ty.clone();
                            self.mismatch(s, "the stored value", t, &dt);
                        }
                        if st.maybe(place.local) && self.owning(&d.ty) {
                            let n = self.lname(place.local);
                            self.serr(E_DROPS, s, format!("{n} may still hold a value that owns storage or is linear; it must be dropped or moved before it is overwritten"));
                        }
                    }
                    Self::set_init(&mut st, place.local, true);
                } else {
                    if !Self::is_init(&st, place.local) {
                        let n = self.lname(place.local);
                        self.serr(E_INIT, s, format!("root {n} of the place is not definitely initialized"));
                    }
                    let pt = self.place_ty(s, place, &st);
                    if let (Some(pt), Some(t)) = (&pt, &t) {
                        self.mismatch(s, "the stored value", t, pt);
                    }
                    if let Some(h) = st.holes.iter().map(|h| &h.place).find(|h| h.proj.len() < place.proj.len() && may_contain(h, place)) {
                        let hn = self.pname(h);
                        self.serr(E_INIT, s, format!("a write into `{hn}`, which was dropped"));
                    } else if let Some(k) = st.holes.iter().position(|h| h.place == *place) {
                        if !st.holes[k].definite && pt.as_ref().is_some_and(|pt| self.owning(pt)) {
                            self.serr(E_DROPS, s, "an overwrite of an owning place that was not dropped on every path".into());
                        } else {
                            st.holes.remove(k);
                        }
                    } else if pt.as_ref().is_some_and(|pt| self.owning(pt)) {
                        self.serr(E_DROPS, s, "an overwrite of an initialised place that owns storage or is linear (a `Drop` of the place must precede it)".into());
                    } else {
                        st.holes.retain(|h| !is_prefix(place, &h.place));
                    }
                    st.clobber(place, false);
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
                let moved = matches!(scrutinee, Operand::Move(_));
                let Some(t) = self.operand(s, scrutinee, &mut st) else { return Some(st) };
                if self.quiet == 0 {
                    let pats: Vec<Pat> = arms.iter().map(|a| Pat::from(&a.pattern)).collect();
                    let item = format!("{}: `{}`", self.item, pretty::pretty_stmt(p, self.locals, s));
                    self.v.check_arms(&t, &pats, s.span, &item, false);
                }
                let linear = moved && self.v.is_linear(&t);
                let option_payload = match self.v.strip(&t) {
                    Ty::Option(e) => Some((**e).clone()),
                    _ => None,
                };
                let mut out: Option<Init> = None;
                for (k, a) in arms.iter().enumerate() {
                    let mut arm = st.clone();
                    match &a.pattern {
                        Pattern::Some(binder) => {
                            if let Some(e) = &option_payload {
                                if !self.v.is_copy(e) {
                                    self.serr(E_PATTERNS, s, format!("arm {k}: `Some` patterns are the 0.1 spelling for Copy payloads; a non-Copy payload is matched with `Bind {{ variant: 1, .. }}`"));
                                }
                            }
                            if let Some(l) = binder {
                                if let Some(lt) = self.fresh_dst(s, *l, &arm, "pattern binder") {
                                    if let Some(e) = &option_payload {
                                        self.mismatch(s, "the payload binder", &lt, e);
                                    }
                                }
                                Self::set_init(&mut arm, *l, true);
                            }
                        }
                        Pattern::Bind { variant, binds } => {
                            if option_payload.as_ref().is_some_and(|e| *variant != 1 || self.v.is_copy(e)) {
                                self.serr(E_PATTERNS, s, format!("arm {k}: an Option is matched with `None`, `Some` (Copy payload) or `Bind {{ variant: 1, .. }}` (non-Copy payload)"));
                            }
                            match self.v.payload_of(&t, *variant) {
                                Some(fields) if fields.len() == binds.len() => {
                                    for (j, (b, ft)) in binds.iter().zip(&fields).enumerate() {
                                        match b {
                                            Some(l) => {
                                                if let Some(lt) = self.fresh_dst(s, *l, &arm, "pattern binder") {
                                                    self.mismatch(s, &format!("binder {j}"), &lt, ft);
                                                }
                                                Self::set_init(&mut arm, *l, true);
                                            }
                                            None if moved && self.v.is_linear(ft) => {
                                                self.serr(E_DROPS, s, format!("arm {k}: payload field {j} is linear and would be dropped (it needs a binder)"));
                                            }
                                            None => {}
                                        }
                                    }
                                }
                                _ => {
                                    let ts = self.v.ty_s(&t);
                                    self.serr(E_PATTERNS, s, format!("arm {k}: a binding pattern on variant {variant} with {} slots does not fit a scrutinee of type `{ts}`", binds.len()));
                                }
                            }
                        }
                        Pattern::Variant(v) if linear => {
                            if self.v.payload_of(&t, *v).is_some_and(|fs| fs.iter().any(|f| self.v.is_linear(f))) {
                                self.serr(E_DROPS, s, format!("arm {k}: the linear payload of variant {v} would be dropped"));
                            }
                        }
                        Pattern::Wildcard if linear => {
                            self.serr(E_DROPS, s, format!("arm {k}: a wildcard arm would drop a linear scrutinee"));
                        }
                        _ => {}
                    }
                    let end = self.block(&a.body, arm);
                    out = join(out, end);
                }
                out
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                let partial = self.func.as_ref().is_some_and(|(_, f, _)| f.partial);
                if decreases.is_empty() && !partial {
                    self.serr(E_LOOPS, s, "a loop without `decreases`".into());
                }
                self.loops.push(LoopFrame { in_head: false, breaks: None, conts: None });
                let mut pre = st.clone();
                let mut stable = false;
                self.quiet += 1;
                for _ in 0..self.fix_cap {
                    let (_, back) = self.loop_round(s, head, cond, body, &pre);
                    let next = match back {
                        Some(b) => pre.merge(&b),
                        None => pre.clone(),
                    };
                    if next == pre {
                        stable = true;
                        break;
                    }
                    pre = next;
                }
                self.quiet -= 1;
                if !stable {
                    self.serr(E_LOOPS, s, "loop initialisation and drop facts did not reach a fixed point".into());
                }
                for c in invariants {
                    self.check_spec(&c.prop, &pre, &mut Vec::new(), Some(&Ty::Bool), "loop invariant");
                }
                for m in decreases {
                    self.check_spec(m, &pre, &mut Vec::new(), None, "measure");
                    if self.quiet == 0 && !matches!(m.ty, Ty::MathInt | Ty::MathNat) {
                        self.serr(E_SPEC_TYPING, s, "a loop measure component is not an int".into());
                    }
                }
                let (exit, _) = self.loop_round(s, head, cond, body, &pre);
                self.loops.pop();
                exit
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
                self.return_rule(s, &st);
                None
            }
            StmtKind::Unreachable => None,
            StmtKind::Ghost(k) => {
                self.v.span_ok(s.span, self.item);
                self.ghost(k, s.span, &mut st, &mut Vec::new(), true);
                Some(st)
            }
            StmtKind::Break { depth } | StmtKind::Continue { depth } => {
                let is_break = matches!(s.kind, StmtKind::Break { .. });
                let n = self.loops.len();
                if *depth as usize >= n {
                    self.serr(E_LOOP_DEPTH, s, format!("depth {depth} does not name an enclosing loop of this body ({n} enclosing)"));
                    return None;
                }
                let idx = n - 1 - *depth as usize;
                if self.loops[idx].in_head {
                    self.serr(E_LOOP_DEPTH, s, format!("depth {depth} names a loop from inside that loop's head"));
                    return None;
                }
                let frame = &mut self.loops[idx];
                if is_break {
                    frame.breaks = join(frame.breaks.take(), Some(st));
                } else {
                    frame.conts = join(frame.conts.take(), Some(st));
                }
                None
            }
            StmtKind::VariantCheck { place, variant } => {
                self.root_init(s, place, &st);
                if let Some(t) = self.place_ty(s, place, &st) {
                    match self.v.variant_count(&t) {
                        None => {
                            let ts = self.v.ty_s(&t);
                            self.serr(E_VARIANT_PROVENANCE, s, format!("a `VariantCheck` of a place of type `{ts}`, which is not an enum or Option"));
                        }
                        Some(n) if *variant as usize >= n => {
                            self.serr(E_VARIANT_PROVENANCE, s, format!("variant {variant} does not exist ({n} variants)"));
                        }
                        Some(_) => {
                            let fact = (place.clone(), *variant);
                            if !st.variants.contains(&fact) {
                                st.variants.push(fact);
                            }
                        }
                    }
                }
                Some(st)
            }
            StmtKind::Drop { place } => {
                self.drop_stmt(s, place, &mut st);
                Some(st)
            }
            StmtKind::Spawn { dst, callee, args } => self.spawn(s, *dst, *callee, args, st),
            StmtKind::WithLock { dst, mutex, callee, args } => self.with_lock(s, *dst, mutex, *callee, args, st),
        }
    }

    /// One pass over a loop from the state `pre` at its head: the state after the loop (the
    /// head's exit when the condition is false, joined with every `break` to it) and the
    /// state at the back edge (the end of the body joined with every `continue` to it).
    fn loop_round(&mut self, s: &Stmt, head: &[Stmt], cond: &Operand, body: &[Stmt], pre: &Init) -> (Option<Init>, Option<Init>) {
        let top = self.loops.len() - 1;
        self.loops[top] = LoopFrame { in_head: true, breaks: None, conts: None };
        let after_head = self.block(head, pre.clone());
        self.loops[top].in_head = false;
        let Some(mut h) = after_head else {
            // No normal successor of the head: no condition read, body, back edge or
            // continuation.
            if !body.is_empty() || *cond != Operand::Const(ConstVal::Bool(false)) {
                self.serr(E_LOOPS, s, "the head never completes normally, so the body must be empty and the condition `Const(Bool(false))`".into());
            }
            let f = &mut self.loops[top];
            return (f.breaks.take(), f.conts.take());
        };
        if let Some(t) = self.operand(s, cond, &mut h) {
            self.mismatch(s, "the loop condition", &t, &Ty::Bool);
        }
        let end = self.block(body, h.clone());
        let f = &mut self.loops[top];
        let back = join(end, f.conts.take());
        let exit = join(Some(h), f.breaks.take());
        (exit, back)
    }

    /// [0.2] At `Return` (E0923): every owning or linear local other than the returned one
    /// is uninitialised on every path, and every `&mut` parameter is whole.
    fn return_rule(&mut self, s: &Stmt, st: &Init) {
        if self.func.is_none() {
            return;
        }
        for (i, d) in self.locals.iter().enumerate() {
            let l = LocalId(i as u32);
            if d.ghost {
                continue;
            }
            match self.mode(l) {
                Some(ParamMode::RefMut) => {
                    if !st.full(l) {
                        let n = self.lname(l);
                        self.serr(E_DROPS, s, format!("`&mut` parameter {n} is not fully initialised at `Return` (a dropped part was not refilled)"));
                    }
                }
                Some(ParamMode::Ref) | Some(ParamMode::Ghost) => {}
                Some(ParamMode::Value) | None => {
                    if st.maybe(l) && self.owning(&d.ty) {
                        let n = self.lname(l);
                        let what = if self.v.is_linear(&d.ty) { "linear local" } else { "local" };
                        self.serr(E_DROPS, s, format!("{what} {n} may still be initialised at `Return` (it must be moved or dropped on every path)"));
                    }
                }
            }
        }
    }

    /// [0.2] `Drop { place }` (E0923, E0927).
    fn drop_stmt(&mut self, s: &Stmt, place: &Place, st: &mut Init) {
        let Some(d) = self.decl(place.local) else {
            self.serr(E_STRUCTURE, s, format!("place root #{} does not exist", place.local.0));
            return;
        };
        if d.ghost {
            self.serr(E_GHOST, s, "a `Drop` of a ghost local".into());
            return;
        }
        if self.mode(place.local) == Some(ParamMode::Ref) {
            self.serr(E_DROPS, s, "a `Drop` behind a shared loan".into());
        }
        if self.through_shared(place) {
            self.serr(E_SHARED_WRITE, s, "a `Drop` through a `Deref` of `Shared` (shared values are read-only)".into());
        }
        self.place_init(s, place, st, E_DROPS);
        if let Some(t) = self.place_ty(s, place, st) {
            if self.v.is_linear(&t) {
                self.serr(E_DROPS, s, "a linear value is never dropped (it must be moved)".into());
            } else if self.v.is_copy(&t) {
                self.serr(E_DROPS, s, "a `Drop` of a Copy place (only affine values are dropped)".into());
            }
        }
        if place.proj.is_empty() {
            Self::set_init(st, place.local, false);
        } else {
            st.holes.retain(|h| !is_prefix(place, &h.place));
            st.holes.push(Hole { place: place.clone(), definite: true });
            st.clobber(place, false);
            self.normalise_holes(st, place.local);
        }
    }

    /// The bases along the refinement chain of `t` (not `t` itself).
    fn ref_chain(&self, t: &Ty) -> Vec<Ty> {
        let mut out = Vec::new();
        let mut cur = t;
        for _ in 0..=self.p().types.len() {
            match cur {
                Ty::Refined(id) => match self.v.def(*id) {
                    Some(TypeDef::Refine(r)) => {
                        cur = &r.base;
                        out.push(cur.clone());
                    }
                    _ => break,
                },
                _ => break,
            }
        }
        out
    }

    /// Whether a place of type `t` may be lent at a reference formal of referent type
    /// `formal`: exactly; an array or [0.2] a `Vec` at a slice of its element type
    /// (unsizing); and for a shared loan also after weakening `t` along its refinement chain
    /// or [0.2] at a refinement of the formal's base (Ukehi raises the `refinement`
    /// obligation, ch. 04 §9.4: `&str` from `&[u8]`).
    fn loan_fits(&self, t: &Ty, formal: &Ty, shared: bool) -> bool {
        let unsize = |t: &Ty| match t {
            Ty::Array(e, _) | Ty::Vec(e) => Some(Ty::Slice(e.clone())),
            _ => None,
        };
        let mut place_side = vec![t.clone()];
        if shared {
            place_side.extend(self.ref_chain(t));
        }
        let unsized_: Vec<Ty> = place_side.iter().filter_map(unsize).collect();
        place_side.extend(unsized_);
        let mut formal_side = vec![formal.clone()];
        if shared {
            formal_side.extend(self.ref_chain(formal));
        }
        place_side.iter().any(|x| formal_side.contains(x))
    }

    fn loan(&mut self, s: &Stmt, pl: &Place, pre: &Init, shared: bool, formal: &Ty, k: usize) {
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
        } else if let Some(h) = pre.holes.iter().map(|h| &h.place).find(|h| path_rel(h, pl) != PathRel::Disjoint) {
            let hn = self.pname(h);
            self.serr(E_INIT, s, format!("argument {k}: the lent place overlaps `{hn}`, which was dropped"));
        }
        if !shared && !self.writable(pl.local) {
            let n = self.lname(pl.local);
            self.serr(E_WRITES, s, format!("argument {k}: {n} is lent `&mut` but is not writable"));
        }
        if !shared && self.through_shared(pl) {
            self.serr(E_SHARED_WRITE, s, format!("argument {k}: an exclusive loan through a `Deref` of `Shared` (shared values are read-only)"));
        }
        let Some(t) = self.place_ty(s, pl, pre) else { return };
        if !self.loan_fits(&t, formal, shared) {
            let (a, b) = (self.v.ty_s(&t), self.v.ty_s(formal));
            self.serr(E_LOANS, s, format!("argument {k}: a place of type `{a}` is lent where the referent type is `{b}`{}", if shared { "" } else { " (a `&mut` referent must have exactly the formal type, or be unsized to it)" }));
        }
    }

    /// The executable arguments of a call or `WithLock` against the formals `params` of
    /// `target`: modes, types and loans. Records each argument's occurrence and each
    /// exclusive loan (with whether its formal is a slice, which keeps a `Vec`'s length).
    #[allow(clippy::too_many_arguments)]
    fn lend_args(
        &mut self,
        s: &Stmt,
        target: &'p Func,
        params: &[&'p Param],
        args: &[Arg],
        st: &mut Init,
        pre: &Init,
        occ: &mut Vec<(Place, Occ)>,
        muts: &mut Vec<(Place, bool)>,
    ) {
        let p = self.p();
        for (k, (a, prm)) in args.iter().zip(params).enumerate() {
            let Some(formal) = target.locals.get(prm.local.index()).map(|d| d.ty.clone()) else { continue };
            match (prm.mode, a) {
                (ParamMode::Value, Arg::Value(o)) => {
                    if let Some(t) = self.operand(s, o, st) {
                        self.mismatch(s, &format!("argument {k}"), &t, &formal);
                    }
                    match o {
                        Operand::Copy(l) => occ.push((Place::local(*l), Occ::Read)),
                        Operand::Move(l) => occ.push((Place::local(*l), Occ::Move)),
                        Operand::Const(_) => {}
                    }
                }
                (ParamMode::RefMut, Arg::Scratch(n)) => {
                    if *n == 0 || *n > MAX_SCRATCH_BYTES || formal != Ty::Slice(Box::new(Ty::Int(IntTy::U8))) {
                        self.serr(E_STRUCTURE, s, "invalid call-scoped byte workspace".into());
                    }
                    if target.intrinsic.is_some() || !matches!(s.kind, StmtKind::Call { .. }) {
                        self.serr(E_STRUCTURE, s, "scratch workspaces require an ordinary function".into());
                    }
                    let effects = self.func.as_ref().map_or(&[][..], |(_, f, _)| f.effects.as_slice());
                    let required = self.v.scratch_effect(effects);
                    if !effects.contains(&required) {
                        self.serr(E_EFFECTS, s, format!("scratch_bytes requires the {} effect", required.name()));
                    }
                }
                (ParamMode::Ref, Arg::Shared(pl)) => {
                    self.loan(s, pl, pre, true, &formal, k);
                    occ.push((pl.clone(), Occ::Shared));
                }
                (ParamMode::RefMut, Arg::Mut(pl)) => {
                    self.loan(s, pl, pre, false, &formal, k);
                    occ.push((pl.clone(), Occ::Mut));
                    muts.push((pl.clone(), matches!(self.v.strip(&formal), Ty::Slice(_))));
                }
                (ParamMode::Ref, Arg::Const(n)) => match p.consts.get(*n as usize) {
                    None => self.serr(E_STRUCTURE, s, format!("argument {k}: constant #{n} does not exist")),
                    Some(c) => {
                        if !self.loan_fits(&c.ty, &formal, true) {
                            let (a, b) = (self.v.ty_s(&c.ty), self.v.ty_s(&formal));
                            self.serr(E_LOANS, s, format!("argument {k}: constant {} of type `{a}` is lent where the referent type is `{b}`", c.name));
                        }
                    }
                },
                (mode, _) => {
                    self.serr(E_LOANS, s, format!("argument {k} does not match the parameter mode {mode:?}"));
                }
            }
        }
    }

    /// The loan rule of ch. 03 §6.2 (path-disjointness): two occurrences on one root, at
    /// least one exclusive (`&mut` or a move), conflict unless their paths first differ at
    /// distinct fields or variants. Two index or range steps of one container are left to
    /// Ukehi's `disjoint` obligation.
    fn conflicts(&mut self, s: &Stmt, occ: &[(Place, Occ)]) {
        if self.quiet > 0 {
            return;
        }
        let excl = |k: Occ| matches!(k, Occ::Mut | Occ::Move);
        let mut reported = BTreeSet::new();
        for i in 0..occ.len() {
            for j in i + 1..occ.len() {
                let ((a, ka), (b, kb)) = (&occ[i], &occ[j]);
                if a.local != b.local || !(excl(*ka) || excl(*kb)) || reported.contains(&a.local) {
                    continue;
                }
                if path_rel(a, b) == PathRel::Nested {
                    reported.insert(a.local);
                    let n = self.lname(a.local);
                    let kinds: Vec<Occ> = occ.iter().filter(|(p, _)| p.local == a.local).map(|(_, k)| *k).collect();
                    let (x, y) = (self.pname(a), self.pname(b));
                    self.serr(E_LOANS, s, format!("{n} is lent `&mut` or moved and also occurs elsewhere in the same argument list ({kinds:?}; `{x}` and `{y}` overlap)"));
                }
            }
        }
    }

    /// The destination of a call or `WithLock`.
    fn call_dst(&mut self, s: &Stmt, dst: Option<LocalId>, target: &'p Func, occ: &[(Place, Occ)], st: &mut Init) {
        match (dst, target.ret == Ty::Unit) {
            (Some(d), false) => {
                if let Some(t) = self.fresh_dst(s, d, st, "call destination") {
                    let rt = target.ret.clone();
                    self.mismatch(s, "the call destination", &t, &rt);
                }
                if let Some(decl) = self.decl(d) {
                    if !matches!(decl.origin, LocalOrigin::Temp(_)) || decl.mutable {
                        let n = self.lname(d);
                        self.serr(E_LOCALS, s, format!("call destination {n} must be a fresh immutable temporary"));
                    }
                }
                if occ.iter().any(|(l, _)| l.local == d) {
                    let n = self.lname(d);
                    self.serr(E_LOANS, s, format!("call destination {n} is the root of an argument of the same call"));
                }
                Self::set_init(st, d, true);
            }
            (None, true) => {}
            (Some(_), true) => self.serr(E_EXEC_TYPING, s, format!("{} returns () but the call has a destination", target.name)),
            (None, false) => self.serr(E_EXEC_TYPING, s, format!("{} returns a value but the call has no destination", target.name)),
        }
    }

    /// The effects `need` must be contained in the current function's (E0909).
    fn effects_contain(&mut self, s: &Stmt, need: &[Effect], why: &str) {
        let Some((_, f, _)) = self.func else { return };
        for e in need {
            if !f.effects.contains(e) {
                let (fname, e) = (f.name.to_string(), e.name());
                self.serr(E_EFFECTS, s, format!("{why} uses `{e}`, not in the effects of {fname}"));
            }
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
            self.effects_contain(s, &target.effects, &format!("calls {} which", target.name));
            if !f.partial && target.partial {
                self.serr(E_PARTIAL, s, format!("a total function calls the partial function {}", target.name));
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
        let mut occ: Vec<(Place, Occ)> = Vec::new();
        let mut muts: Vec<(Place, bool)> = Vec::new();
        self.lend_args(s, target, &value_params, args, &mut st, &pre, &mut occ, &mut muts);
        for (g, prm) in ghost_args.iter().zip(&ghost_params) {
            if let Some(d) = target.locals.get(prm.local.index()) {
                let t = d.ty.clone();
                self.check_spec(g, &pre, &mut Vec::new(), Some(&t), "ghost argument");
            }
            mentioned_outside_old(g, &mut |l| occ.push((Place::local(l), Occ::Read)));
        }
        self.conflicts(s, &occ);
        for (pl, elements_only) in &muts {
            st.clobber(pl, *elements_only);
        }
        self.call_dst(s, dst, target, &occ, &mut st);
        Some(st)
    }

    /// [0.2] `Spawn { dst, callee, args }` (E0924, E0909).
    fn spawn(&mut self, s: &Stmt, dst: LocalId, callee: FnId, args: &[Operand], mut st: Init) -> Option<Init> {
        let p = self.p();
        let Some(target) = p.fns.get(callee.index()) else {
            self.serr(E_STRUCTURE, s, format!("spawned fn #{} does not exist", callee.0));
            return Some(st);
        };
        if target.intrinsic.is_some() {
            self.serr(E_TASKS, s, format!("{} is an intrinsic; a task runs a function with a body", target.name));
        }
        if target.params.iter().any(|x| x.mode != ParamMode::Value) {
            self.serr(E_TASKS, s, format!("every parameter of the spawned function {} must be a `Value` parameter", target.name));
        }
        let mut occ: Vec<(Place, Occ)> = Vec::new();
        if args.len() != target.params.len() {
            self.serr(E_TASKS, s, format!("{} takes {} arguments, given {}", target.name, target.params.len(), args.len()));
        } else {
            for (k, (o, prm)) in args.iter().zip(&target.params).enumerate() {
                let formal = target.locals.get(prm.local.index()).map(|d| d.ty.clone());
                if let (Some(t), Some(formal)) = (self.operand(s, o, &mut st), formal) {
                    if t != formal {
                        let (a, b) = (self.v.ty_s(&t), self.v.ty_s(&formal));
                        self.serr(E_TASKS, s, format!("argument {k} has type `{a}`, the parameter `{b}`"));
                    }
                }
                match o {
                    Operand::Copy(l) => occ.push((Place::local(*l), Occ::Read)),
                    Operand::Move(l) => occ.push((Place::local(*l), Occ::Move)),
                    Operand::Const(_) => {}
                }
            }
        }
        self.conflicts(s, &occ);
        let mut need = vec![Effect::Alloc, Effect::Thread];
        need.extend(target.effects.iter().copied());
        self.effects_contain(s, &need, &format!("spawning {}", target.name));
        if let Some(t) = self.fresh_dst(s, dst, &st, "spawn destination") {
            let want = Ty::Option(Box::new(Ty::Task(Box::new(target.ret.clone()))));
            if t != want {
                let (a, b) = (self.v.ty_s(&t), self.v.ty_s(&want));
                self.serr(E_TASKS, s, format!("the spawn destination has type `{a}`, expected `{b}`"));
            }
        }
        if let Some(decl) = self.decl(dst) {
            if !matches!(decl.origin, LocalOrigin::Temp(_)) || decl.mutable {
                let n = self.lname(dst);
                self.serr(E_LOCALS, s, format!("spawn destination {n} must be a fresh immutable temporary"));
            }
        }
        if occ.iter().any(|(l, _)| l.local == dst) {
            let n = self.lname(dst);
            self.serr(E_LOANS, s, format!("spawn destination {n} is an argument of the same statement"));
        }
        Self::set_init(&mut st, dst, true);
        Some(st)
    }

    /// [0.2] `WithLock { dst, mutex, callee, args }` (E0924, E0909).
    fn with_lock(&mut self, s: &Stmt, dst: Option<LocalId>, mutex: &Place, callee: FnId, args: &[Arg], mut st: Init) -> Option<Init> {
        let p = self.p();
        self.root_init(s, mutex, &st);
        let content = match self.place_ty(s, mutex, &st) {
            Some(t) => match self.v.strip(&t) {
                Ty::Mutex(c) => Some((**c).clone()),
                _ => {
                    let ts = self.v.ty_s(&t);
                    self.serr(E_TASKS, s, format!("the lock place has type `{ts}`, which is not a `Mutex`"));
                    None
                }
            },
            None => None,
        };
        let Some(target) = p.fns.get(callee.index()) else {
            self.serr(E_STRUCTURE, s, format!("lock body fn #{} does not exist", callee.0));
            return Some(st);
        };
        if target.intrinsic.is_some() {
            self.serr(E_TASKS, s, format!("{} is an intrinsic; a lock body is a function with a body", target.name));
        }
        if target.partial {
            self.serr(E_TASKS, s, format!("the lock body {} must be total", target.name));
        }
        if target.effects.iter().any(|e| *e != Effect::Alloc) {
            self.serr(E_TASKS, s, format!("the effects of the lock body {} must be contained in {{alloc}}", target.name));
        }
        if target.params.iter().any(|x| x.mode == ParamMode::Ghost) {
            self.serr(E_TASKS, s, format!("the lock body {} has ghost parameters", target.name));
            return Some(st);
        }
        let params: Vec<&Param> = target.params.iter().collect();
        match params.first() {
            Some(first) if first.mode == ParamMode::RefMut => {
                let formal = target.locals.get(first.local.index()).map(|d| d.ty.clone());
                if let (Some(c), Some(formal)) = (&content, formal) {
                    if *c != formal {
                        let (a, b) = (self.v.ty_s(c), self.v.ty_s(&formal));
                        self.serr(E_TASKS, s, format!("the lock content has type `{a}`, the first parameter of the lock body `&mut {b}`"));
                    }
                }
            }
            _ => self.serr(E_TASKS, s, format!("the first parameter of the lock body {} must be `&mut` of the lock content", target.name)),
        }
        if args.len() + 1 != params.len() {
            self.serr(E_TASKS, s, format!("the lock body {} takes {} arguments after the content, given {}", target.name, params.len().saturating_sub(1), args.len()));
            return Some(st);
        }
        let mut need = vec![Effect::Thread];
        need.extend(target.effects.iter().copied());
        self.effects_contain(s, &need, &format!("locking with {}", target.name));
        let pre = st.clone();
        let mut occ: Vec<(Place, Occ)> = vec![(mutex.clone(), Occ::Shared)];
        let mut muts: Vec<(Place, bool)> = Vec::new();
        self.lend_args(s, target, &params[1..], args, &mut st, &pre, &mut occ, &mut muts);
        self.conflicts(s, &occ);
        for (pl, elements_only) in &muts {
            st.clobber(pl, *elements_only);
        }
        self.call_dst(s, dst, target, &occ, &mut st);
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
                    let full = st.full_vec();
                    let cx = self.spec_cx_owned(&full);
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
                    if matches!(a.pattern, SpecPattern::Some(Some(_)) | SpecPattern::Bind { .. }) {
                        if self.quiet == 0 {
                            let full = st.full_vec();
                            let cx = self.spec_cx_owned(&full);
                            let mut seen = std::mem::take(&mut self.seen);
                            self.v.spec_pattern(&cx, scrutinee, &a.pattern, scope, &mut seen, scrutinee);
                            self.seen = seen;
                        } else {
                            match &a.pattern {
                                SpecPattern::Some(Some(b)) => scope.push((b.id, b.ty.clone())),
                                SpecPattern::Bind { binders, .. } => binders.iter().flatten().for_each(|b| scope.push((b.id, b.ty.clone()))),
                                SpecPattern::Some(None)
                                | SpecPattern::None
                                | SpecPattern::Variant(_)
                                | SpecPattern::Bool(_)
                                | SpecPattern::Int(_)
                                | SpecPattern::Wildcard => {}
                            }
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

    fn spec_cx_owned<'s>(&self, st: &'s [bool]) -> SpecCx<'s>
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
        // Every other node, including the 0.2 map, set, tag and capacity terms: its direct
        // children through `collect_children` (an exhaustive match), skipping `Old` subtrees.
        _ => {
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
        SpecKind::Machine(_, _, xs) | SpecKind::BigBits(_, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => {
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
