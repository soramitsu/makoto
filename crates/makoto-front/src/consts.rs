//! Constants (ch. 01 §3.2, ch. 02 §7, ch. 03 §1 rule 9): compile-time evaluation of `const`
//! initializers and array lengths in the closed constant fragment, with the executable
//! semantics of every operator, arbitrary-precision intermediates and each operator's domain
//! check. Every refinement predicate met during evaluation — in strict evaluation order,
//! including the element of a zero-length repeat and fields a projection later discards — is
//! decided by evaluation, and a false one is a compile-time error. Constants raise no proof
//! obligation, so nothing downstream checks what is missed here.
//!
//! The evaluated value is recorded in `Program.consts` as a literal tree (always `Array`,
//! never `Repeat`; a `Coerce` at each refined scalar leaf) and inlined at every use.

mod functions;

use crate::codes;
use crate::env::{Ctx, Def, Env, Lazy};
use crate::types::{arithmetic_operand, int_ty, operator_note, Pos};
use makoto_base::{Diagnostic, Span};
use makoto_core::{BoundId, IntTy, MachineOp, Spec, SpecBinOp, SpecKind, SpecPattern, Ty, TypeId};
use makoto_syntax::ast::{self, BinaryOp, CastKind, ExprKind, IntBound, PatternKind, UnaryOp};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// A closed executable value.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum CValue {
    Unit,
    Bool(bool),
    /// An executable integer (its type is the type the value is used at).
    Int(BigInt),
    Variant(u32),
    Struct(Vec<CValue>),
    Array(Vec<CValue>),
    Some(Box<CValue>),
    None,
    /// The value of an expression in a branch that is not taken (type-checked only).
    Unknown,
}

fn big(v: i128) -> BigInt {
    BigInt::from(v)
}

fn in_range(t: IntTy, v: &BigInt) -> bool {
    t.contains_big(v)
}

/// `v` modulo `2^N`, reinterpreted in `t`.
pub(crate) fn wrap(t: IntTy, v: &BigInt) -> BigInt {
    let m = BigInt::one() << t.bits();
    let mut r = ((v % &m) + &m) % &m;
    if t.signed() && r > t.max_big() {
        r -= &m;
    }
    r
}

/// Two's-complement bits of `v` at width N, as a non-negative integer.
fn to_bits(t: IntTy, v: &BigInt) -> BigInt {
    let m = BigInt::one() << t.bits();
    ((v % &m) + &m) % &m
}

fn from_bits(t: IntTy, bits: &BigInt) -> BigInt {
    wrap(t, bits)
}

/// Truncating division and remainder (ch. 01 §6.1).
fn trunc_divrem(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    let q = a / b; // BigInt division truncates toward zero
    let r = a - &q * b;
    (q, r)
}

/// Euclidean division and remainder (ch. 02 §2.1): remainder always >= 0.
pub(crate) fn euclid_divrem(a: &BigInt, b: &BigInt) -> (BigInt, BigInt) {
    let (mut q, mut r) = trunc_divrem(a, b);
    if r.is_negative() {
        if b.is_positive() {
            q -= 1;
            r += b;
        } else {
            q += 1;
            r -= b;
        }
    }
    (q, r)
}

/// An executable binary operator on machine integers of type `t` (shift amounts are `u32`).
/// `Err` names the violated domain.
pub(crate) fn exec_binop(op: BinaryOp, t: IntTy, a: &BigInt, b: &BigInt) -> Result<BigInt, &'static str> {
    let checked = |v: BigInt| if in_range(t, &v) { Ok(v) } else { Err("arithmetic overflow") };
    match op {
        BinaryOp::Add => checked(a + b),
        BinaryOp::Sub => checked(a - b),
        BinaryOp::Mul => checked(a * b),
        BinaryOp::AddWrap => Ok(wrap(t, &(a + b))),
        BinaryOp::SubWrap => Ok(wrap(t, &(a - b))),
        BinaryOp::MulWrap => Ok(wrap(t, &(a * b))),
        BinaryOp::Div | BinaryOp::Rem => {
            if b.is_zero() {
                return Err("division by zero");
            }
            if t.signed() && *a == t.min_big() && *b == big(-1) {
                return Err("division overflow (`MIN / -1`)");
            }
            let (q, r) = trunc_divrem(a, b);
            Ok(if op == BinaryOp::Div { q } else { r })
        }
        BinaryOp::Shl | BinaryOp::ShlWrap | BinaryOp::Shr => {
            let k = b.to_u32().unwrap_or(u32::MAX);
            if k >= t.bits() {
                return Err("shift amount not below the width of the type");
            }
            match op {
                BinaryOp::Shl => {
                    let v = a * (BigInt::one() << k);
                    if in_range(t, &v) {
                        Ok(v)
                    } else {
                        Err("left shift overflow")
                    }
                }
                BinaryOp::ShlWrap => Ok(wrap(t, &(a * (BigInt::one() << k)))),
                _ => {
                    // floor(a / 2^k): zero-fill for unsigned, sign-extending for signed.
                    let d = BigInt::one() << k;
                    Ok(euclid_divrem(a, &d).0)
                }
            }
        }
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
            let x = to_bits(t, a);
            let y = to_bits(t, b);
            let r = match op {
                BinaryOp::BitAnd => x & y,
                BinaryOp::BitOr => x | y,
                _ => x ^ y,
            };
            Ok(from_bits(t, &r))
        }
        _ => Err("not an arithmetic operator"),
    }
}

pub(crate) fn bit_not(t: IntTy, a: &BigInt) -> BigInt {
    let x = to_bits(t, a);
    let mask = (BigInt::one() << t.bits()) - 1;
    from_bits(t, &(x ^ mask))
}

/// One short constant expression such as `1 << 4_000_000_000` could otherwise occupy half a
/// gigabyte while the compiler runs. The bound applies to compile-time evaluation only.
const MAX_CONST_SHIFT_BITS: u64 = 1 << 26;

/// Evaluator of constant expressions for one constant (or array length).
pub(crate) struct ConstEval<'e, 'a> {
    pub env: &'e mut Env<'a>,
    pub cx: Ctx,
    /// Positive while evaluating a branch that is not taken: typing is checked, domain and
    /// refinement checks are not made.
    dry: u32,
    locals: Vec<functions::Local>,
    in_function: bool,
    remaining: usize,
}

type R<T> = Result<T, ()>;

impl<'a> Env<'a> {
    /// Evaluate constant `idx` (once) and return its declared type and value.
    pub fn force_const(&mut self, idx: usize, use_span: Span) -> R<(Ty, CValue)> {
        match &self.consts[idx].value {
            Lazy::Done(v) => {
                let ty = self.consts[idx].ty.done().cloned().ok_or(())?;
                return Ok((ty, v.clone()));
            }
            Lazy::Failed => return Err(()),
            Lazy::Busy => {
                let name = self.consts[idx].name.clone();
                let span = self.consts[idx].src.item.span;
                self.push_diag(
                    Diagnostic::error(codes::TYPE_CYCLE, use_span, format!("the value of constant `{name}` depends on itself"))
                        .with_label(span, "defined here"),
                );
                if self.quiet == 0 {
                    self.consts[idx].value = Lazy::Failed;
                }
                return Err(());
            }
            Lazy::Todo => {}
        }
        self.consts[idx].value = Lazy::Busy;
        let r = self.eval_const_item(idx);
        if matches!(self.consts[idx].value, Lazy::Failed) {
            return Err(());
        }
        match r {
            Ok((ty, v)) => {
                self.consts[idx].ty = Lazy::Done(ty.clone());
                self.consts[idx].value = Lazy::Done(v.clone());
                Ok((ty, v))
            }
            Err(()) => {
                // Not memoized while diagnostics are suppressed (see `force_type`).
                self.consts[idx].value = if self.quiet > 0 { Lazy::Todo } else { Lazy::Failed };
                Err(())
            }
        }
    }

    fn eval_const_item(&mut self, idx: usize) -> R<(Ty, CValue)> {
        let src = self.consts[idx].src;
        let c = self.consts[idx].c;
        let cx = src.ctx();
        if self.v02() && matches!(c.ty.kind, ast::TypeKind::Str) {
            let ExprKind::Str(s) = &c.value.kind else {
                self.err(codes::NOT_CONSTANT, c.value.span, "a str constant requires a string literal");
                return Err(());
            };
            if std::str::from_utf8(&s.bytes).is_err() {
                self.err(codes::NOT_CONSTANT, c.value.span, "a str constant must be valid UTF-8");
                return Err(());
            }
            let bytes = s.bytes.iter().map(|&b| CValue::Int(BigInt::from(b))).collect();
            return Ok((Ty::byte_array(s.bytes.len() as u32), CValue::Array(bytes)));
        }
        let ty = self.resolve_type(cx, &c.ty)?;
        if !self.check_formation(&ty, Pos::Exec, c.ty.span) {
            return Err(());
        }
        if matches!(ty, Ty::Unit) {
            // Accepted: `()` is a value like any other.
        }
        let mut ev = ConstEval::new(self, cx);
        let v = ev.eval_at(&c.value, &ty)?;
        Ok((ty, v))
    }

    /// Evaluate an array length: a constant expression of type `usize` in `0..=65535`.
    pub fn eval_array_len(&mut self, cx: Ctx, e: &ast::Expr) -> R<u32> {
        let mut ev = ConstEval::new(self, cx);
        let v = ev.eval_at(e, &Ty::Int(IntTy::Usize))?;
        match v {
            CValue::Int(n) if n <= big(65535) => Ok(n.to_u32().unwrap_or(0)),
            CValue::Int(n) => {
                self.err(codes::BAD_ARRAY_LENGTH, e.span, format!("array length {n} exceeds 65535"));
                Err(())
            }
            _ => Err(()),
        }
    }

    /// A call-scoped byte allocation uses the same closed constant fragment as an array length.
    pub fn eval_scratch_capacity(&mut self, cx: Ctx, e: &ast::Expr) -> R<u32> {
        let mut ev = ConstEval::new(self, cx);
        let CValue::Int(size) = ev.eval_at(e, &Ty::Int(IntTy::Usize))? else { return Err(()) };
        let limit = makoto_core::MAX_SCRATCH_BYTES;
        if let Some(capacity) = size.to_u32().filter(|n| (1..=limit).contains(n)) {
            return Ok(capacity);
        }
        self.err(codes::BAD_ARGUMENTS, e.span, format!("scratch capacity must be a constant usize in 1..={limit}"));
        Err(())
    }

    /// The literal tree of a constant value at type `ty` (ch. 03 §2 `ConstDef.value`): scalar
    /// leaves at their erased base types, `Coerce` at each refined scalar leaf, arrays always
    /// as `Array`.
    pub fn literal_tree(&mut self, v: &CValue, ty: &Ty, span: Span) -> Spec {
        match ty {
            Ty::Refined(_) => {
                let base = self.strip(ty);
                let inner = self.literal_tree(v, &base, span);
                Spec::new(SpecKind::Coerce(Box::new(inner)), ty.clone(), span)
            }
            Ty::Unit => Spec::new(SpecKind::Unit, Ty::Unit, span),
            Ty::Bool => Spec::new(SpecKind::Bool(matches!(v, CValue::Bool(true))), Ty::Bool, span),
            Ty::Int(_) | Ty::BigInt | Ty::BigUint => {
                let n = match v {
                    CValue::Int(n) => n.to_string(),
                    _ => "0".into(),
                };
                Spec::new(SpecKind::Int(n), ty.clone(), span)
            }
            Ty::Enum(id) => {
                let i = match v {
                    CValue::Variant(i) => *i,
                    _ => 0,
                };
                Spec::new(SpecKind::Variant(*id, i, Vec::new()), ty.clone(), span)
            }
            Ty::Array(et, _) => {
                let xs = match v {
                    CValue::Array(xs) => xs.iter().map(|x| self.literal_tree(x, et, span)).collect(),
                    _ => Vec::new(),
                };
                Spec::new(SpecKind::Array(xs), ty.clone(), span)
            }
            Ty::Option(et) => match v {
                CValue::Some(x) => {
                    let inner = self.literal_tree(x, et, span);
                    Spec::new(SpecKind::Some(Box::new(inner)), ty.clone(), span)
                }
                _ => Spec::new(SpecKind::None, ty.clone(), span),
            },
            Ty::Struct(id) => {
                let fields = self.struct_fields(*id);
                let xs = match v {
                    CValue::Struct(xs) => xs.iter().zip(&fields).map(|(x, f)| self.literal_tree(x, &f.ty, span)).collect(),
                    _ => Vec::new(),
                };
                Spec::new(SpecKind::Struct(*id, xs), ty.clone(), span)
            }
            _ => Spec::new(SpecKind::Unit, Ty::Unit, span),
        }
    }

    /// Decide every refinement at the scalar leaves of a closed value of type `ty` (the
    /// leaves are taken to be at their erased base types).
    pub fn check_value_refinements(&mut self, v: &CValue, ty: &Ty, span: Span) -> R<()> {
        match (ty, v) {
            (Ty::Refined(_), _) => {
                let base = self.strip(ty);
                self.check_const_refinement(v, &base, ty, span)
            }
            (Ty::Array(et, _), CValue::Array(xs)) => {
                for x in xs {
                    self.check_value_refinements(x, et, span)?;
                }
                Ok(())
            }
            (Ty::Option(et), CValue::Some(x)) => self.check_value_refinements(x, et, span),
            _ => Ok(()),
        }
    }

    /// The natural type of a use of a constant of declared type `ty`: scalar leaves of arrays
    /// and options, and the whole value if scalar, at their erased base types (ch. 03 §2).
    pub fn erase_leaves(&mut self, ty: &Ty) -> Ty {
        match ty {
            Ty::Refined(_) if self.is_scalar(ty) => self.strip(ty),
            Ty::Array(e, n) => Ty::Array(Box::new(self.erase_leaves(e)), *n),
            Ty::Option(e) => Ty::Option(Box::new(self.erase_leaves(e))),
            other => other.clone(),
        }
    }

    /// The refinement predicates a value moving from type `from` to type `to` (same erased
    /// base) must satisfy, base to outermost: every refinement of `to`'s chain that `from`'s
    /// chain lacks. `nat` is reported as `Ty::MathNat`.
    pub fn missing_refinements(&mut self, from: &Ty, to: &Ty) -> Vec<Ty> {
        let have = self.refinement_chain(from);
        let want = self.refinement_chain(to);
        let mut out: Vec<Ty> = want
            .into_iter()
            .filter(|t| matches!(t, Ty::Refined(_) | Ty::MathNat) && !have.contains(t))
            .collect();
        out.reverse();
        out
    }

    /// Decide the refinement predicates that a closed value entering type `to` from type
    /// `from` must satisfy (constant evaluation). Reports a false or undecidable predicate.
    pub fn check_const_refinement(&mut self, v: &CValue, from: &Ty, to: &Ty, span: Span) -> R<()> {
        for r in self.missing_refinements(from, to) {
            let Ty::Refined(id) = r else { continue };
            let idx = self.type_idx(id);
            let pred = self.force_pred(idx)?;
            let name = self.type_name(id);
            let mut active = BTreeSet::from([id]);
            let mut ev = SpecEval { env: self, bound: BTreeMap::new(), self_value: Some(v.clone()), active: &mut active };
            match ev.eval(&pred) {
                Ok(SVal::Bool(true)) => {}
                Ok(_) => {
                    self.err(
                        codes::CONST_REFINEMENT,
                        span,
                        format!("this constant value does not satisfy the refinement predicate of `{name}` (constants are checked at compile time)"),
                    );
                    return Err(());
                }
                Err(why) => {
                    self.err(
                        codes::CONST_REFINEMENT,
                        span,
                        format!("the refinement predicate of `{name}` cannot be decided for this constant value: {why}"),
                    );
                    return Err(());
                }
            }
        }
        Ok(())
    }
}

impl<'e, 'a> ConstEval<'e, 'a> {
    fn err(&mut self, code: &str, span: Span, msg: impl Into<String>) {
        self.env.err(code, span, msg);
    }

    fn domain(&mut self, span: Span, what: &str) -> R<CValue> {
        if self.dry > 0 {
            return Ok(CValue::Unknown);
        }
        self.err(codes::CONST_DOMAIN, span, format!("constant evaluation fails: {what}"));
        Err(())
    }

    /// Evaluate `e` at exactly type `ty` (with the coercions of ch. 02 §7 checked).
    pub fn eval_at(&mut self, e: &ast::Expr, ty: &Ty) -> R<CValue> {
        let (t, v) = self.eval(e, Some(ty))?;
        self.coerce(v, &t, ty, e.span)
    }

    fn coerce(&mut self, v: CValue, from: &Ty, to: &Ty, span: Span) -> R<CValue> {
        if from == to {
            return Ok(v);
        }
        let scalars = self.env.is_scalar(from) && self.env.is_scalar(to);
        if scalars && self.env.strip(from) == self.env.strip(to) {
            if self.dry == 0 && v != CValue::Unknown {
                self.env.check_const_refinement(&v, from, to, span)?;
            }
            return Ok(v);
        }
        let (a, b) = (self.env.ty_str(from), self.env.ty_str(to));
        self.err(codes::TYPE_MISMATCH, span, format!("mismatched types: expected `{b}`, found `{a}`"));
        Err(())
    }

    /// The type of `e` if it is fixed independently of its context (`None` for untyped
    /// literals and the like).
    fn synth(&mut self, e: &ast::Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::ByteString(s) => Some(Ty::byte_array(s.bytes.len() as u32)),
            ExprKind::Int(l) => l.suffix.map(crate::types::suffix_ty),
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Unit => Some(Ty::Unit),
            ExprKind::Paren(x) => self.synth(x),
            ExprKind::IntBound { ty, .. } => Some(Ty::Int(int_ty(*ty))),
            ExprKind::Cast { ty, .. } => self.env.resolve_type(self.cx, ty).ok(),
            ExprKind::Unary { op: UnaryOp::Not, operand, .. } => self.synth(operand),
            ExprKind::Unary { op: UnaryOp::Neg, operand, .. } => self.synth(operand),
            ExprKind::Binary { op, lhs, rhs, .. } => match op {
                BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge | BinaryOp::And | BinaryOp::Or => {
                    Some(Ty::Bool)
                }
                BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => self.synth(lhs),
                _ => {
                    let t = self.synth(lhs).or_else(|| self.synth(rhs))?;
                    Some(self.env.strip(&t))
                }
            },
            ExprKind::Call(call) => self.call_type(call),
            ExprKind::Path(p) => {
                if let Some(i) = self.local(p) {
                    return Some(self.locals[i].ty.clone());
                }
                if self.env.length_argument(self.cx, p).is_some() {
                    return Some(Ty::Int(IntTy::Usize));
                }
                let def = self.resolve_value_quiet(p)?;
                match def {
                    ValueRef::Const(idx) => {
                        let t = self.env.consts[idx].ty.done().cloned().or_else(|| {
                            let c = self.env.consts[idx].c;
                            let cx = self.env.consts[idx].src.ctx();
                            self.env.resolve_type(cx, &c.ty).ok()
                        })?;
                        Some(self.env.erase_leaves(&t))
                    }
                    ValueRef::Variant(id, _) => Some(Ty::Enum(id)),
                }
            }
            ExprKind::Field { base, field } => {
                let bt = self.synth(base)?;
                let Ty::Struct(id) = self.env.strip(&bt) else { return None };
                self.env.struct_fields(id).into_iter().find(|f| f.name == field.name).map(|f| f.ty)
            }
            ExprKind::Index { base, .. } => match self.synth(base)? {
                Ty::Array(t, _) => Some(*t),
                _ => None,
            },
            ExprKind::Len(_) => Some(Ty::Int(IntTy::Usize)),
            ExprKind::StructLit(s) => match self.env.resolve_item(self.cx, &s.path) {
                Ok(Def::Type(idx)) => self.env.type_of_def(idx, s.path.span).ok(),
                _ => None,
            },
            ExprKind::OptionSome(x) => self.synth(x).map(|t| Ty::Option(Box::new(t))),
            ExprKind::Array(xs) => {
                for x in xs {
                    if let Some(t) = self.synth(x) {
                        return Some(Ty::Array(Box::new(t), xs.len() as u32));
                    }
                }
                None
            }
            ExprKind::If(i) => {
                let t = i.then_block.tail.as_ref().and_then(|t| self.synth(t));
                t.or_else(|| match &i.else_branch {
                    Some(ast::Else::Block(b)) => b.tail.as_ref().and_then(|t| self.synth(t)),
                    _ => None,
                })
            }
            ExprKind::Block(b) if b.stmts.is_empty() => b.tail.as_ref().and_then(|t| self.synth(t)),
            _ => None,
        }
    }

    fn resolve_value_quiet(&mut self, p: &ast::Path) -> Option<ValueRef> {
        self.env.quiet += 1;
        let r = self.resolve_value(p).ok();
        self.env.quiet -= 1;
        r
    }

    fn resolve_value(&mut self, p: &ast::Path) -> R<ValueRef> {
        if let Some(prefix) = &p.prefix {
            if !self.env.is_module(&prefix.name) {
                // `Enum::Variant`
                let tp = ast::Path { prefix: None, name: prefix.clone(), span: prefix.span };
                return match self.env.resolve_item(self.cx, &tp)? {
                    Def::Type(idx) => {
                        let t = self.env.type_of_def(idx, prefix.span)?;
                        let Ty::Enum(id) = t else {
                            self.err(codes::WRONG_KIND, prefix.span, format!("`{}` is not an enum", prefix.name));
                            return Err(());
                        };
                        let vs = self.env.enum_variants(id);
                        match vs.iter().position(|v| *v == p.name.name) {
                            Some(i) => Ok(ValueRef::Variant(id, i as u32)),
                            None => {
                                self.err(codes::UNKNOWN_MEMBER, p.name.span, format!("enum `{}` has no variant `{}`", prefix.name, p.name.name));
                                Err(())
                            }
                        }
                    }
                    other => {
                        let n = self.env.def_name(other);
                        self.err(codes::WRONG_KIND, prefix.span, format!("`{n}` is not an enum"));
                        Err(())
                    }
                };
            }
            if self.env.lookup_local_ns(self.cx.module, &prefix.name).is_some_and(|d| matches!(d, Def::Type(_))) {
                self.err(codes::AMBIGUOUS_PATH, prefix.span, format!("`{}` names both a module and a type in scope", prefix.name));
                return Err(());
            }
        }
        match self.env.resolve_item(self.cx, p)? {
            Def::Const(idx) => Ok(ValueRef::Const(idx)),
            other => {
                let n = self.env.def_name(other);
                self.err(codes::NOT_CONSTANT, p.span, format!("`{n}` cannot be used in a constant expression (only constants, literals and enum variants)"));
                Err(())
            }
        }
    }

    /// The type a use of a constant (declared `declared`, value `v`) takes where `expected`
    /// is expected: the expected type itself when it has the same erased shape (its leaf
    /// refinements are then decided on the value), else the erased natural type.
    fn const_use_type(&mut self, v: &CValue, declared: &Ty, expected: Option<&Ty>, span: Span) -> R<Ty> {
        let natural = self.env.erase_leaves(declared);
        if let Some(t) = expected {
            if !self.env.is_scalar(t) && self.env.erase_leaves(t) == natural {
                if self.dry == 0 {
                    self.env.check_value_refinements(v, t, span)?;
                }
                return Ok(t.clone());
            }
        }
        Ok(natural)
    }

    fn int_literal(&mut self, l: &ast::IntLit, negative: bool, expected: Option<&Ty>, span: Span) -> R<(Ty, CValue)> {
        let (ty, value) = self.env.integer_literal(l, negative, expected, span, false)?;
        Ok((ty, CValue::Int(value)))
    }

    fn eval(&mut self, e: &ast::Expr, expected: Option<&Ty>) -> R<(Ty, CValue)> {
        let span = e.span;
        if self.in_function {
            self.step(span)?;
        }
        match &e.kind {
            ExprKind::Int(l) => self.int_literal(l, false, expected, span),
            ExprKind::Bool(b) => Ok((Ty::Bool, CValue::Bool(*b))),
            ExprKind::Unit => Ok((Ty::Unit, CValue::Unit)),
            ExprKind::Paren(x) => self.eval(x, expected),
            ExprKind::IntBound { ty, bound } => {
                let t = int_ty(*ty);
                let v = match bound {
                    IntBound::Min => t.min_big(),
                    IntBound::Max => t.max_big(),
                };
                Ok((Ty::Int(t), CValue::Int(v)))
            }
            ExprKind::Path(p) if self.local(p).is_some() => {
                let local = &self.locals[self.local(p).unwrap()];
                Ok((local.ty.clone(), local.value.clone()))
            }
            ExprKind::Path(p) if self.env.length_argument(self.cx, p).is_some() => {
                let n = self.env.length_argument(self.cx, p).expect("length parameter");
                Ok((Ty::Int(IntTy::Usize), CValue::Int(n.into())))
            }
            ExprKind::Path(p) => match self.resolve_value(p)? {
                ValueRef::Variant(id, i) => Ok((Ty::Enum(id), CValue::Variant(i))),
                ValueRef::Const(idx) => {
                    let (ty, v) = self.env.force_const(idx, span)?;
                    let t = self.const_use_type(&v, &ty, expected, span)?;
                    Ok((t, v))
                }
            },
            ExprKind::Unary { op: UnaryOp::Neg, operand, .. } => {
                if let ExprKind::Int(l) = &operand.kind {
                    return self.int_literal(l, true, expected, span);
                }
                let (t, v) = self.eval(operand, expected)?;
                let base = self.env.strip(&t);
                if base == Ty::BigInt {
                    return Ok((base, match v {
                        CValue::Int(n) => CValue::Int(-n),
                        _ => CValue::Unknown,
                    }));
                }
                let Ty::Int(it) = base else {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_OPERANDS, span, format!("cannot negate a value of type `{ts}`"));
                    return Err(());
                };
                if !it.signed() {
                    self.err(codes::BAD_OPERANDS, span, format!("unary `-` is defined on signed types only, not `{it}`"));
                    return Err(());
                }
                match v {
                    CValue::Int(n) => {
                        let r = -n;
                        if in_range(it, &r) {
                            Ok((base, CValue::Int(r)))
                        } else {
                            Ok((base, self.domain(span, "negation overflow")?))
                        }
                    }
                    _ => Ok((base, CValue::Unknown)),
                }
            }
            ExprKind::Unary { op: UnaryOp::Not, operand, .. } => {
                let (t, v) = self.eval(operand, expected)?;
                let base = self.env.strip(&t);
                match (&base, v) {
                    (Ty::Bool, CValue::Bool(b)) => Ok((Ty::Bool, CValue::Bool(!b))),
                    (Ty::Int(it), CValue::Int(n)) => Ok((base.clone(), CValue::Int(bit_not(*it, &n)))),
                    (Ty::BigInt, CValue::Int(n)) => Ok((base, CValue::Int(-n - 1))),
                    (Ty::Bool | Ty::Int(_) | Ty::BigInt, _) => Ok((base, CValue::Unknown)),
                    _ => {
                        let ts = self.env.ty_str(&t);
                        self.err(codes::BAD_OPERANDS, span, format!("cannot apply `!` to a value of type `{ts}`"));
                        Err(())
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, expected, span),
            ExprKind::Cast { expr, kind, ty, .. } => {
                let to = self.env.resolve_type(self.cx, ty)?;
                if !matches!(to, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                    self.err(codes::BAD_CAST, ty.span, "casts are integer-to-integer only");
                    return Err(());
                }
                let (t, v) = self.eval(expr, to.is_big().then_some(&to))?;
                let base = self.env.strip(&t);
                if !matches!(base, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_CAST, expr.span, format!("casts are integer-to-integer only; the operand has type `{ts}`"));
                    return Err(());
                }
                if *kind == CastKind::AsWrap && (to.is_big() || base.is_big()) {
                    self.err(codes::BAD_CAST, span, "wrapping casts require machine integers");
                    return Err(());
                }
                let CValue::Int(n) = v else { return Ok((to, CValue::Unknown)) };
                let value = match to {
                    Ty::Int(it) if *kind == CastKind::AsWrap => CValue::Int(wrap(it, &n)),
                    Ty::Int(it) if !in_range(it, &n) => self.domain(span, &format!("value {n} is out of the range of `{it}`"))?,
                    Ty::BigUint if n.is_negative() => self.domain(span, "negative value converted to BigUint")?,
                    _ => CValue::Int(n),
                };
                Ok((to, value))
            }
            ExprKind::Array(xs) => {
                let et = match expected {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => None,
                };
                let et = match et {
                    Some(t) => t,
                    None => match xs.iter().find_map(|x| self.synth(x)) {
                        Some(t) => t,
                        None if xs.is_empty() => {
                            self.err(codes::CANNOT_INFER, span, "cannot infer the element type of an empty array");
                            return Err(());
                        }
                        None => Ty::Int(IntTy::I32),
                    },
                };
                if xs.len() > 65535 {
                    self.err(codes::BAD_ARRAY_LENGTH, span, format!("an array literal of {} elements; arrays have at most 65535", xs.len()));
                    return Err(());
                }
                let mut out = Vec::new();
                for x in xs {
                    out.push(self.eval_at(x, &et)?);
                }
                Ok((Ty::Array(Box::new(et), xs.len() as u32), CValue::Array(out)))
            }
            ExprKind::Repeat { elem, len } => {
                let et = match expected {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => self.synth(elem),
                };
                let (et, v) = match et {
                    Some(t) => {
                        let v = self.eval_at(elem, &t)?;
                        (t, v)
                    }
                    None => self.eval(elem, None)?,
                };
                let n = self.env.eval_array_len(self.cx, len)?;
                Ok((Ty::Array(Box::new(et), n), CValue::Array(vec![v; n as usize])))
            }
            ExprKind::StructLit(s) => {
                let t = match self.env.resolve_item(self.cx, &s.path)? {
                    Def::Type(idx) => self.env.type_of_def(idx, s.path.span)?,
                    other => {
                        let n = self.env.def_name(other);
                        self.err(codes::WRONG_KIND, s.path.span, format!("`{n}` is not a struct"));
                        return Err(());
                    }
                };
                let Ty::Struct(id) = self.env.strip(&t) else {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::WRONG_KIND, s.path.span, format!("`{ts}` is not a struct"));
                    return Err(());
                };
                let fields = self.env.struct_fields(id);
                let local = self.env.struct_module(id) == self.cx.module;
                let mut vals: Vec<Option<CValue>> = vec![None; fields.len()];
                let mut seen = BTreeSet::new();
                for fi in &s.fields {
                    let Some(k) = fields.iter().position(|f| f.name == fi.name.name) else {
                        let n = self.env.type_name(id);
                        self.err(codes::BAD_STRUCT_LITERAL, fi.name.span, format!("struct `{n}` has no field `{}`", fi.name.name));
                        return Err(());
                    };
                    if !seen.insert(k) {
                        self.err(codes::BAD_STRUCT_LITERAL, fi.name.span, format!("field `{}` is given twice", fi.name.name));
                        return Err(());
                    }
                    if !local && !fields[k].public {
                        let n = self.env.type_name(id);
                        self.err(codes::PRIVATE_FIELD, fi.name.span, format!("field `{}` of `{n}` is private to its module", fi.name.name));
                        return Err(());
                    }
                    // Field initializers are evaluated in textual order.
                    vals[k] = Some(self.eval_at(&fi.value, &fields[k].ty)?);
                }
                let mut out = Vec::new();
                for (k, v) in vals.into_iter().enumerate() {
                    match v {
                        Some(v) => out.push(v),
                        None => {
                            self.err(codes::BAD_STRUCT_LITERAL, span, format!("missing field `{}`", fields[k].name));
                            return Err(());
                        }
                    }
                }
                let value = CValue::Struct(out);
                if self.dry == 0 && matches!(t, Ty::Refined(_)) {
                    self.env.check_const_refinement(&value, &Ty::Struct(id), &t, span)?;
                }
                Ok((t, value))
            }
            ExprKind::OptionSome(x) => {
                let pt = match expected {
                    Some(Ty::Option(t)) => Some((**t).clone()),
                    _ => self.synth(x),
                };
                let (pt, v) = match pt {
                    Some(t) => {
                        let v = self.eval_at(x, &t)?;
                        (t, v)
                    }
                    None => self.eval(x, None)?,
                };
                if !self.env.is_option_payload(&pt) {
                    let ts = self.env.ty_str(&pt);
                    self.err(codes::BAD_TYPE_POSITION, x.span, format!("the payload of `Option` must be an executable Copy type, not `{ts}`"));
                    return Err(());
                }
                Ok((Ty::Option(Box::new(pt)), CValue::Some(Box::new(v))))
            }
            ExprKind::OptionNone => match expected {
                Some(t @ Ty::Option(_)) => Ok((t.clone(), CValue::None)),
                _ => {
                    self.err(codes::CANNOT_INFER, span, "cannot infer the type of `None`");
                    Err(())
                }
            },
            ExprKind::Field { base, field } => {
                let (t, v) = self.eval(base, None)?;
                let Ty::Struct(id) = self.env.strip(&t) else {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_PROJECTION, field.span, format!("no field `{}` on a value of type `{ts}`", field.name));
                    return Err(());
                };
                let fields = self.env.struct_fields(id);
                let Some(k) = fields.iter().position(|f| f.name == field.name) else {
                    let n = self.env.type_name(id);
                    self.err(codes::UNKNOWN_MEMBER, field.span, format!("struct `{n}` has no field `{}`", field.name));
                    return Err(());
                };
                if self.env.struct_module(id) != self.cx.module && !fields[k].public {
                    let n = self.env.type_name(id);
                    self.err(codes::PRIVATE_FIELD, field.span, format!("field `{}` of `{n}` is private to its module", field.name));
                    return Err(());
                }
                let fv = match v {
                    CValue::Struct(mut xs) if k < xs.len() => xs.swap_remove(k),
                    _ => CValue::Unknown,
                };
                Ok((fields[k].ty.clone(), fv))
            }
            ExprKind::Index { base, index } => {
                let (t, v) = self.eval(base, None)?;
                let Ty::Array(et, _) = t else {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_PROJECTION, span, format!("cannot index a value of type `{ts}`"));
                    return Err(());
                };
                let iv = self.eval_at(index, &Ty::Int(IntTy::Usize))?;
                match (v, iv) {
                    (CValue::Array(xs), CValue::Int(i)) => match i.to_usize().filter(|i| *i < xs.len()) {
                        Some(i) => Ok((*et, xs[i].clone())),
                        None => Ok((*et, self.domain(span, &format!("index {i} is out of bounds for length {}", xs.len()))?)),
                    },
                    _ => Ok((*et, CValue::Unknown)),
                }
            }
            ExprKind::Len(base) => {
                let (t, v) = self.eval(base, None)?;
                let Ty::Array(_, n) = t else {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_PROJECTION, span, format!("`len()` of a value of type `{ts}`"));
                    return Err(());
                };
                let _ = v;
                Ok((Ty::Int(IntTy::Usize), CValue::Int(big(n as i128))))
            }
            ExprKind::If(i) => self.eval_if(i, expected),
            ExprKind::Match(m) => self.eval_match(m, expected, span),
            ExprKind::Block(b) if self.in_function => self.const_block(b, expected),
            ExprKind::Block(b) => {
                if !b.stmts.is_empty() {
                    self.err(codes::NOT_CONSTANT, b.stmts[0].span, "a constant expression cannot contain statements");
                    return Err(());
                }
                match &b.tail {
                    Some(t) => self.eval(t, expected),
                    None => Ok((Ty::Unit, CValue::Unit)),
                }
            }
            ExprKind::Unreachable => {
                let t = expected.cloned().unwrap_or(Ty::Unit);
                Ok((t, self.domain(span, "`unreachable` is evaluated")?))
            }
            ExprKind::Call(call) => self.call(call, span),
            ExprKind::ByteString(s) => {
                let bytes = s.bytes.iter().map(|&b| CValue::Int(BigInt::from(b))).collect();
                Ok((Ty::byte_array(s.bytes.len() as u32), CValue::Array(bytes)))
            }
            ExprKind::Str(_) => {
                self.err(codes::NOT_CONSTANT, span, "not supported in 0.1: strings as values");
                Err(())
            }
            _ => {
                self.err(codes::NOT_CONSTANT, span, "this construct is not allowed in a constant expression");
                Err(())
            }
        }
    }

    fn eval_if(&mut self, i: &ast::IfExpr, expected: Option<&Ty>) -> R<(Ty, CValue)> {
        let c = self.eval_at(&i.cond, &Ty::Bool)?;
        let take_then = match c {
            CValue::Bool(b) => Some(b),
            _ => None,
        };
        let Some(els) = &i.else_branch else {
            if self.in_function {
                let skip = take_then != Some(true);
                self.dry += u32::from(skip);
                let result = self.const_block(&i.then_block, Some(&Ty::Unit));
                self.dry -= u32::from(skip);
                let (ty, v) = result?;
                self.coerce(v, &ty, &Ty::Unit, i.then_block.span)?;
                return Ok((Ty::Unit, CValue::Unit));
            }
            self.err(codes::UNIT_EXPECTED, i.span, "an `if` without `else` has no value in a constant expression");
            return Err(());
        };
        let then_expr = ast::Expr { kind: ExprKind::Block(i.then_block.clone()), span: i.then_block.span };
        let else_expr = match els {
            ast::Else::Block(b) => ast::Expr { kind: ExprKind::Block(b.clone()), span: b.span },
            ast::Else::If(x) => ast::Expr { kind: ExprKind::If((**x).clone()), span: x.span },
        };
        let ty = match expected {
            Some(t) => t.clone(),
            None => match self.synth(&then_expr).or_else(|| self.synth(&else_expr)) {
                Some(t) => t,
                None => Ty::Int(IntTy::I32),
            },
        };
        if take_then != Some(true) {
            self.dry += 1;
        }
        let a = self.eval_at(&then_expr, &ty);
        if take_then != Some(true) {
            self.dry -= 1;
        }
        if take_then != Some(false) {
            self.dry += 1;
        }
        let b = self.eval_at(&else_expr, &ty);
        if take_then != Some(false) {
            self.dry -= 1;
        }
        let (a, b) = (a?, b?);
        Ok((ty, match take_then {
            Some(true) => a,
            Some(false) => b,
            None => CValue::Unknown,
        }))
    }

    fn eval_match(&mut self, m: &ast::MatchExpr, expected: Option<&Ty>, span: Span) -> R<(Ty, CValue)> {
        let (st, sv) = self.eval(&m.scrutinee, None)?;
        let pats: Vec<&ast::Pattern> = m.arms.iter().map(|a| &a.pattern).collect();
        crate::patterns::check_patterns(self.env, self.cx, &st, &pats, span)?;
        let ty = match expected {
            Some(t) => t.clone(),
            None => m.arms.iter().find_map(|a| self.synth(&a.body)).unwrap_or(Ty::Int(IntTy::I32)),
        };
        let mut chosen: Option<usize> = None;
        if sv != CValue::Unknown {
            for (k, a) in m.arms.iter().enumerate() {
                if crate::patterns::const_matches(self.env, self.cx, &a.pattern, &sv) {
                    chosen = Some(k);
                    break;
                }
            }
        }
        let mut result = CValue::Unknown;
        let mut failed = false;
        for (k, a) in m.arms.iter().enumerate() {
            if let PatternKind::OptionSome(ast::SomeBinding::Name(n)) = &a.pattern.kind {
                self.err(codes::NOT_CONSTANT, n.span, "a constant expression cannot bind a variable");
                failed = true;
                continue;
            }
            let taken = chosen == Some(k);
            if !taken {
                self.dry += 1;
            }
            match self.eval_at(&a.body, &ty) {
                Ok(v) => {
                    if taken {
                        result = v;
                    }
                }
                Err(()) => failed = true,
            }
            if !taken {
                self.dry -= 1;
            }
        }
        if failed {
            return Err(());
        }
        Ok((ty, result))
    }

    fn binary(&mut self, op: BinaryOp, lhs: &ast::Expr, rhs: &ast::Expr, expected: Option<&Ty>, span: Span) -> R<(Ty, CValue)> {
        match op {
            BinaryOp::And | BinaryOp::Or => {
                let a = self.eval_at(lhs, &Ty::Bool)?;
                let decided = match (op, &a) {
                    (BinaryOp::And, CValue::Bool(false)) => Some(false),
                    (BinaryOp::Or, CValue::Bool(true)) => Some(true),
                    _ => None,
                };
                let unknown = a == CValue::Unknown;
                // Short-circuit: the right operand is evaluated only when needed.
                if decided.is_some() || unknown {
                    self.dry += 1;
                }
                let b = self.eval_at(rhs, &Ty::Bool);
                if decided.is_some() || unknown {
                    self.dry -= 1;
                }
                let b = b?;
                Ok((Ty::Bool, match decided {
                    Some(d) => CValue::Bool(d),
                    None if unknown => CValue::Unknown,
                    None => b,
                }))
            }
            BinaryOp::Implies | BinaryOp::Iff => {
                self.err(codes::SPEC_IN_EXEC, span, format!("`{}` exists only in specifications", op.as_str()));
                Err(())
            }
            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let t = match self.synth(lhs).or_else(|| self.synth(rhs)) {
                    Some(t) => t,
                    None => Ty::Int(IntTy::I32),
                };
                let (ta, a) = self.eval(lhs, Some(&t))?;
                let (tb, b) = self.eval(rhs, Some(&ta))?;
                let (sa, sb) = (self.env.strip(&ta), self.env.strip(&tb));
                let same = if self.env.is_scalar(&ta) && self.env.is_scalar(&tb) { sa == sb } else { ta == tb };
                if !same {
                    let (x, y) = (self.env.ty_str(&ta), self.env.ty_str(&tb));
                    self.err(codes::BAD_OPERANDS, span, format!("cannot compare `{x}` with `{y}`"));
                    return Err(());
                }
                let ordered = !matches!(op, BinaryOp::Eq | BinaryOp::Ne);
                if ordered && !matches!(sa, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                    let x = self.env.ty_str(&ta);
                    self.err(codes::BAD_OPERANDS, span, format!("ordered comparison of non-integers (`{x}`)"));
                    return Err(());
                }
                if !ordered && !self.env.is_copy(&ta) {
                    let x = self.env.ty_str(&ta);
                    self.err(codes::EQ_NOT_COPY, span, format!("`==` requires a Copy type, not `{x}`"));
                    return Err(());
                }
                if a == CValue::Unknown || b == CValue::Unknown {
                    return Ok((Ty::Bool, CValue::Unknown));
                }
                let r = match op {
                    BinaryOp::Eq => a == b,
                    BinaryOp::Ne => a != b,
                    _ => {
                        let (CValue::Int(x), CValue::Int(y)) = (&a, &b) else { return Ok((Ty::Bool, CValue::Unknown)) };
                        match op {
                            BinaryOp::Lt => x < y,
                            BinaryOp::Le => x <= y,
                            BinaryOp::Gt => x > y,
                            _ => x >= y,
                        }
                    }
                };
                Ok((Ty::Bool, CValue::Bool(r)))
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => {
                let hint = expected.map(|t| self.env.strip(t)).filter(|t| arithmetic_operand(t, op));
                let t = self.synth(lhs).or(hint).unwrap_or(Ty::Int(IntTy::I32));
                let (ta, a) = self.eval(lhs, Some(&t))?;
                let base = self.env.strip(&ta);
                if !arithmetic_operand(&base, op) {
                    let x = self.env.ty_str(&ta);
                    let note = operator_note(&base, op);
                    self.err(codes::BAD_OPERANDS, span, format!("cannot shift a value of type `{x}`{note}"));
                    return Err(());
                }
                let b = self.eval_at(rhs, &Ty::Int(IntTy::U32))?;
                self.int_op(op, base, a, b, span)
            }
            _ => {
                let hint = expected.map(|t| self.env.strip(t)).filter(|t| arithmetic_operand(t, op));
                let t = self.synth(lhs).or_else(|| self.synth(rhs)).map(|t| self.env.strip(&t)).or(hint).unwrap_or(Ty::Int(IntTy::I32));
                let (ta, a) = self.eval(lhs, Some(&t))?;
                let sa = self.env.strip(&ta);
                let (tb, b) = self.eval(rhs, Some(&sa))?;
                let sb = self.env.strip(&tb);
                if !arithmetic_operand(&sa, op) {
                    let x = self.env.ty_str(&ta);
                    let note = operator_note(&sa, op);
                    self.err(codes::BAD_OPERANDS, span, format!("operator `{}` is not defined on operands of type `{x}`{note}", op.as_str()));
                    return Err(());
                }
                if sb != sa {
                    let (x, y) = (self.env.ty_str(&ta), self.env.ty_str(&tb));
                    self.err(codes::BAD_OPERANDS, span, format!("operands of `{}` have different types `{x}` and `{y}` (there are no implicit conversions)", op.as_str()));
                    return Err(());
                }
                self.int_op(op, sa, a, b, span)
            }
        }
    }

    fn int_op(&mut self, op: BinaryOp, ty: Ty, a: CValue, b: CValue, span: Span) -> R<(Ty, CValue)> {
        let (CValue::Int(x), CValue::Int(y)) = (a, b) else { return Ok((ty, CValue::Unknown)) };
        let result = match ty {
            Ty::Int(it) => exec_binop(op, it, &x, &y),
            Ty::BigInt | Ty::BigUint => match op {
                BinaryOp::Add => Ok(x + y),
                BinaryOp::Sub if ty == Ty::BigUint && x < y => Err("BigUint subtraction underflow"),
                BinaryOp::Sub => Ok(x - y),
                BinaryOp::Mul => Ok(x * y),
                BinaryOp::Div | BinaryOp::Rem if y.is_zero() => Err("division by zero"),
                BinaryOp::Div => Ok(x / y),
                BinaryOp::Rem => Ok(x % y),
                BinaryOp::BitAnd => Ok(x & y),
                BinaryOp::BitOr => Ok(x | y),
                BinaryOp::BitXor => Ok(x ^ y),
                BinaryOp::Shl | BinaryOp::Shr => {
                    let k = u32::try_from(&y).expect("checked u32 shift count");
                    if op == BinaryOp::Shr {
                        Ok(x >> k)
                    } else if !x.is_zero() && x.bits() + u64::from(k) > MAX_CONST_SHIFT_BITS {
                        Err("a shift result too large to evaluate at compile time")
                    } else {
                        Ok(x << k)
                    }
                }
                _ => unreachable!("checked arbitrary-precision operator"),
            },
            _ => unreachable!("checked integer operand"),
        };
        match result {
            Ok(v) => Ok((ty, CValue::Int(v))),
            Err(why) => Ok((ty, self.domain(span, why)?)),
        }
    }
}

enum ValueRef {
    Const(usize),
    Variant(TypeId, u32),
}

// ---------------------------------------------------------------------------------------------
// Closed evaluation of refinement predicates

/// A closed specification value.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SVal {
    Int(BigInt),
    Bool(bool),
    Unit,
    Variant(u32),
    Struct(Vec<SVal>),
    Seq(Vec<SVal>),
    Some(Box<SVal>),
    None,
}

impl SVal {
    fn from_c(v: &CValue) -> Result<SVal, String> {
        Ok(match v {
            CValue::Unit => SVal::Unit,
            CValue::Bool(b) => SVal::Bool(*b),
            CValue::Int(n) => SVal::Int(n.clone()),
            CValue::Variant(i) => SVal::Variant(*i),
            CValue::Struct(xs) => SVal::Struct(xs.iter().map(SVal::from_c).collect::<Result<_, _>>()?),
            CValue::Array(xs) => SVal::Seq(xs.iter().map(SVal::from_c).collect::<Result<_, _>>()?),
            CValue::Some(x) => SVal::Some(Box::new(SVal::from_c(x)?)),
            CValue::None => SVal::None,
            CValue::Unknown => return Err("unknown value".into()),
        })
    }
}

struct SpecEval<'e, 'a> {
    env: &'e mut Env<'a>,
    bound: BTreeMap<BoundId, SVal>,
    self_value: Option<CValue>,
    // Constant evaluation can precede the check of the completed Core graph.
    // A cached predicate is already elaborated, but may still be evaluating.
    active: &'e mut BTreeSet<TypeId>,
}

impl SpecEval<'_, '_> {
    fn int(&mut self, e: &Spec) -> Result<BigInt, String> {
        match self.eval(e)? {
            SVal::Int(n) => Ok(n),
            _ => Err("not an integer".into()),
        }
    }

    fn boolean(&mut self, e: &Spec) -> Result<bool, String> {
        match self.eval(e)? {
            SVal::Bool(b) => Ok(b),
            _ => Err("not a Boolean".into()),
        }
    }

    fn seq(&mut self, e: &Spec) -> Result<Vec<SVal>, String> {
        match self.eval(e)? {
            SVal::Seq(xs) => Ok(xs),
            _ => Err("not a sequence".into()),
        }
    }

    fn eval(&mut self, e: &Spec) -> Result<SVal, String> {
        Ok(match &e.kind {
            SpecKind::SelfValue => SVal::from_c(self.self_value.as_ref().ok_or("`self` outside a refinement")?)?,
            SpecKind::Bound(b) => self.bound.get(b).cloned().ok_or("unbound variable")?,
            SpecKind::Int(s) => SVal::Int(s.parse().map_err(|_| "bad literal")?),
            SpecKind::Bool(b) => SVal::Bool(*b),
            SpecKind::Unit => SVal::Unit,
            SpecKind::IntMin(t) => SVal::Int(t.min_big()),
            SpecKind::IntMax(t) => SVal::Int(t.max_big()),
            SpecKind::Lift(x) => self.eval(x)?,
            SpecKind::Coerce(x) => {
                let v = self.eval(x)?;
                for r in self.env.missing_refinements(&x.ty, &e.ty) {
                    match r {
                        Ty::MathNat => {
                            if matches!(&v, SVal::Int(n) if n.is_negative()) {
                                return Err("a negative value coerced to `nat`".into());
                            }
                        }
                        Ty::Refined(id) => {
                            let idx = self.env.type_idx(id);
                            let pred = self.env.force_pred(idx).map_err(|_| "ill-formed refinement")?;
                            let cv = sval_to_c(&v)?;
                            if !self.active.insert(id) {
                                return Err(format!("a cyclic refinement of `{}`", self.env.type_name(id)));
                            }
                            let mut inner = SpecEval { env: self.env, bound: BTreeMap::new(), self_value: Some(cv), active: self.active };
                            let holds = inner.boolean(&pred);
                            self.active.remove(&id);
                            if !holds? {
                                return Err(format!("a value that violates `{}` is coerced to it", self.env.type_name(id)));
                            }
                        }
                        _ => {}
                    }
                }
                v
            }
            SpecKind::Not(x) => SVal::Bool(!self.boolean(x)?),
            SpecKind::Neg(x) => SVal::Int(-self.int(x)?),
            SpecKind::Binary(op, a, b) => {
                use SpecBinOp::*;
                match op {
                    And => SVal::Bool(self.boolean(a)? && self.boolean(b)?),
                    Or => SVal::Bool(self.boolean(a)? || self.boolean(b)?),
                    Implies => SVal::Bool(!self.boolean(a)? || self.boolean(b)?),
                    Iff => SVal::Bool(self.boolean(a)? == self.boolean(b)?),
                    Eq => SVal::Bool(self.eval(a)? == self.eval(b)?),
                    Ne => SVal::Bool(self.eval(a)? != self.eval(b)?),
                    _ => {
                        let x = self.int(a)?;
                        let y = self.int(b)?;
                        match op {
                            Add => SVal::Int(x + y),
                            Sub => SVal::Int(x - y),
                            Mul => SVal::Int(x * y),
                            Div | Mod => {
                                if y.is_zero() {
                                    return Err("division by zero".into());
                                }
                                let (q, r) = euclid_divrem(&x, &y);
                                SVal::Int(if *op == Div { q } else { r })
                            }
                            Lt => SVal::Bool(x < y),
                            Le => SVal::Bool(x <= y),
                            Gt => SVal::Bool(x > y),
                            _ => SVal::Bool(x >= y),
                        }
                    }
                }
            }
            SpecKind::BigBits(op, args) => {
                let xs: Vec<BigInt> = args.iter().map(|a| self.int(a)).collect::<Result<_, _>>()?;
                let a = xs.first().ok_or("bitwise operation without operands")?;
                if *op == MachineOp::Shl && xs.get(1).and_then(ToPrimitive::to_u64).is_none_or(|k| a.bits() + k > MAX_CONST_SHIFT_BITS) {
                    return Err("a shift result too large to evaluate at compile time".into());
                }
                SVal::Int(makoto_core::big_bits(*op, a, xs.get(1)).ok_or("invalid arbitrary-precision bitwise operation")?)
            }
            SpecKind::Machine(op, t, args) => {
                let xs: Vec<BigInt> = args.iter().map(|a| self.int(a)).collect::<Result<_, _>>()?;
                let bop = match op {
                    MachineOp::Cast if !in_range(*t, &xs[0]) => return Err("specification cast out of range".into()),
                    MachineOp::Cast => return Ok(SVal::Int(xs[0].clone())),
                    MachineOp::CastWrap => return Ok(SVal::Int(wrap(*t, &xs[0]))),
                    MachineOp::BitNot => return Ok(SVal::Int(bit_not(*t, &xs[0]))),
                    MachineOp::BitAnd => BinaryOp::BitAnd,
                    MachineOp::BitOr => BinaryOp::BitOr,
                    MachineOp::BitXor => BinaryOp::BitXor,
                    MachineOp::Shl => BinaryOp::Shl,
                    MachineOp::ShlWrap => BinaryOp::ShlWrap,
                    MachineOp::Shr => BinaryOp::Shr,
                    MachineOp::AddWrap => BinaryOp::AddWrap,
                    MachineOp::SubWrap => BinaryOp::SubWrap,
                    MachineOp::MulWrap => BinaryOp::MulWrap,
                };
                SVal::Int(exec_binop(bop, *t, &xs[0], &xs[1]).map_err(|e| e.to_string())?)
            }
            SpecKind::Field(x, i) => match self.eval(x)? {
                SVal::Struct(xs) => xs.get(*i as usize).cloned().ok_or("bad field")?,
                _ => return Err("field of a non-struct".into()),
            },
            SpecKind::View(x) => self.eval(x)?,
            SpecKind::SeqLen(x) => SVal::Int(big(self.seq(x)?.len() as i128)),
            SpecKind::SeqIndex(s, i) => {
                let xs = self.seq(s)?;
                let i = self.int(i)?;
                i.to_usize().and_then(|i| xs.get(i).cloned()).ok_or("sequence index out of range")?
            }
            SpecKind::SeqUpdate(s, i, v) => {
                let mut xs = self.seq(s)?;
                let i = self.int(i)?;
                let v = self.eval(v)?;
                let k = i.to_usize().filter(|k| *k < xs.len()).ok_or("sequence update out of range")?;
                xs[k] = v;
                SVal::Seq(xs)
            }
            SpecKind::SeqSubrange(s, a, b) => {
                let xs = self.seq(s)?;
                let a = self.int(a)?.to_usize().ok_or("subrange out of range")?;
                let b = self.int(b)?.to_usize().ok_or("subrange out of range")?;
                if a > b || b > xs.len() {
                    return Err("subrange out of range".into());
                }
                SVal::Seq(xs[a..b].to_vec())
            }
            SpecKind::SeqPush(s, v) => {
                let mut xs = self.seq(s)?;
                xs.push(self.eval(v)?);
                SVal::Seq(xs)
            }
            SpecKind::SeqConcat(s, t) => {
                let mut xs = self.seq(s)?;
                xs.extend(self.seq(t)?);
                SVal::Seq(xs)
            }
            SpecKind::SeqEmpty => SVal::Seq(Vec::new()),
            SpecKind::SeqLit(xs) | SpecKind::Array(xs) => SVal::Seq(xs.iter().map(|x| self.eval(x)).collect::<Result<_, _>>()?),
            SpecKind::Repeat(x, n) => {
                let v = self.eval(x)?;
                SVal::Seq(vec![v; *n as usize])
            }
            SpecKind::If(c, a, b) => {
                if self.boolean(c)? {
                    self.eval(a)?
                } else {
                    self.eval(b)?
                }
            }
            SpecKind::Match(s, arms) => {
                let v = self.eval(s)?;
                for arm in arms {
                    let hit = match (&arm.pattern, &v) {
                        (SpecPattern::Wildcard, _) => true,
                        (SpecPattern::None, SVal::None) => true,
                        (SpecPattern::Some(b), SVal::Some(x)) => {
                            if let Some(b) = b {
                                self.bound.insert(b.id, (**x).clone());
                            }
                            true
                        }
                        (SpecPattern::Variant(i), SVal::Variant(j)) => i == j,
                        (SpecPattern::Bool(a), SVal::Bool(b)) => a == b,
                        (SpecPattern::Int(s), SVal::Int(n)) => s.parse::<BigInt>().ok().as_ref() == Some(n),
                        _ => false,
                    };
                    if hit {
                        return self.eval(&arm.body);
                    }
                }
                return Err("no match arm applies".into());
            }
            SpecKind::Let(b, v, body) => {
                let v = self.eval(v)?;
                self.bound.insert(b.id, v);
                self.eval(body)?
            }
            SpecKind::Struct(_, xs) => SVal::Struct(xs.iter().map(|x| self.eval(x)).collect::<Result<_, _>>()?),
            SpecKind::Some(x) => SVal::Some(Box::new(self.eval(x)?)),
            SpecKind::None => SVal::None,
            SpecKind::Variant(_, i, payload) if payload.is_empty() => SVal::Variant(*i),
            SpecKind::Local(_) | SpecKind::Result | SpecKind::Old(_) => return Err("not a closed expression".into()),
            SpecKind::Call(..) => return Err("a call".into()),
            SpecKind::Forall(..) | SpecKind::Exists(..) => return Err("a quantifier".into()),
            SpecKind::Variant(..)
            | SpecKind::MapEmpty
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
            | SpecKind::Capacity(_) => return Err("a 0.2 specification term: not supported in 0.1".into()),
        })
    }
}

fn sval_to_c(v: &SVal) -> Result<CValue, String> {
    Ok(match v {
        SVal::Int(n) => CValue::Int(n.clone()),
        SVal::Bool(b) => CValue::Bool(*b),
        SVal::Unit => CValue::Unit,
        SVal::Variant(i) => CValue::Variant(*i),
        SVal::Struct(xs) => CValue::Struct(xs.iter().map(sval_to_c).collect::<Result<_, _>>()?),
        SVal::Seq(xs) => CValue::Array(xs.iter().map(sval_to_c).collect::<Result<_, _>>()?),
        SVal::Some(x) => CValue::Some(Box::new(sval_to_c(x)?)),
        SVal::None => CValue::None,
    })
}

/// Literal value of a scalar constant pattern (used by exhaustiveness and constant `match`).
pub(crate) fn pattern_int(negative: bool, l: &ast::IntLit) -> Option<BigInt> {
    let v: BigInt = l.value.parse().ok()?;
    Some(if negative { -v } else { v })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(v: i128) -> BigInt {
        BigInt::from(v)
    }

    fn op(o: BinaryOp, t: IntTy, a: i128, c: i128) -> Result<i128, &'static str> {
        exec_binop(o, t, &b(a), &b(c)).map(|v| v.to_i128().unwrap())
    }

    // Enter through the front end so the predicate is checked after its source has
    // been typed and lowered. Even an unused constant must satisfy its declared type.
    fn check_refined_constant(predicate: &str, initializer: &str, refusal: Option<&str>) {
        let prefix = format!("type R = i8 where {predicate};\nconst C: R = ");
        let source = format!("{prefix}{initializer};\nfn main() {{}}");
        let result = crate::check_package(&[("src/main.mkt", source.as_bytes())], &crate::Options::default());
        match refusal {
            None => assert!(result.is_ok(), "{source}\n{:?}", result.err()),
            Some(reason) => {
                let errors = result.expect_err("invalid constant accepted");
                let errors: Vec<_> = errors.iter().collect();
                assert_eq!(errors.len(), 1, "{source}\n{errors:?}");
                let error = errors[0];
                assert_eq!(error.code, codes::CONST_REFINEMENT, "{error:?}");
                assert!(error.message.contains(reason), "{error:?}");
                assert_eq!(error.span.lo as usize, prefix.len());
                assert_eq!(error.span.hi as usize, prefix.len() + initializer.len());
            }
        }
    }

    #[test]
    fn constant_refinements_use_euclidean_division_even_for_negative_operands() {
        let bucket = "self / 3 == -2 && self % 3 == 1 && self / -3 == 2 && self % -3 == 1";
        check_refined_constant(bucket, "-5", None);
        check_refined_constant(bucket, "-4", Some("does not satisfy"));
        // Division in the initializer uses executable semantics: it truncates towards zero.
        check_refined_constant("self == -1", "-5 / 3", None);
    }

    #[test]
    fn constant_refinements_only_evaluate_reached_sequence_operations() {
        let lookup = "{ let table: Seq<int> = [10, 20, 30]; \
                      let row = table.update(1, 99).subrange(1, 3); \
                      table[1] == 20 && (self >= row.len() || row[self] == 99) }";
        check_refined_constant(lookup, "0", None);
        check_refined_constant(lookup, "1", Some("does not satisfy"));
        check_refined_constant(lookup, "2", None);
        check_refined_constant(lookup, "-1", Some("sequence index out of range"));
    }

    #[test]
    fn checked_and_wrapping_arithmetic() {
        assert_eq!(op(BinaryOp::Add, IntTy::U8, 200, 55), Ok(255));
        assert!(op(BinaryOp::Add, IntTy::U8, 200, 56).is_err());
        assert_eq!(op(BinaryOp::AddWrap, IntTy::U8, 200, 56), Ok(0));
        assert_eq!(op(BinaryOp::SubWrap, IntTy::U8, 0, 1), Ok(255));
        assert_eq!(op(BinaryOp::MulWrap, IntTy::I8, -128, -1), Ok(-128));
        assert!(op(BinaryOp::Mul, IntTy::I8, -128, -1).is_err());
        let m = u64::MAX as i128;
        assert_eq!(op(BinaryOp::MulWrap, IntTy::U64, m, m), Ok(1));
        assert!(op(BinaryOp::Sub, IntTy::U64, 0, 1).is_err());
    }

    #[test]
    fn truncating_division_and_its_domain() {
        assert_eq!(op(BinaryOp::Div, IntTy::I32, -7, 2), Ok(-3));
        assert_eq!(op(BinaryOp::Rem, IntTy::I32, -7, 2), Ok(-1));
        assert_eq!(op(BinaryOp::Div, IntTy::I32, 7, -2), Ok(-3));
        assert_eq!(op(BinaryOp::Rem, IntTy::I32, 7, -2), Ok(1));
        assert!(op(BinaryOp::Div, IntTy::I32, 1, 0).is_err());
        assert!(op(BinaryOp::Rem, IntTy::I32, i32::MIN as i128, -1).is_err());
        assert_eq!(op(BinaryOp::Div, IntTy::U32, u32::MAX as i128, 1), Ok(u32::MAX as i128));
        // Euclidean, for specifications: the remainder is never negative.
        assert_eq!(euclid_divrem(&b(-7), &b(3)), (b(-3), b(2)));
        assert_eq!(euclid_divrem(&b(7), &b(-2)), (b(-3), b(1)));
        assert_eq!(euclid_divrem(&b(-7), &b(-2)), (b(4), b(1)));
    }

    #[test]
    fn shifts_and_bitwise() {
        assert_eq!(op(BinaryOp::Shl, IntTy::U8, 1, 7), Ok(128));
        assert!(op(BinaryOp::Shl, IntTy::U8, 2, 7).is_err());
        assert!(op(BinaryOp::Shl, IntTy::U8, 1, 8).is_err());
        assert_eq!(op(BinaryOp::ShlWrap, IntTy::U8, 3, 7), Ok(128));
        assert_eq!(op(BinaryOp::Shr, IntTy::I64, -7, 1), Ok(-4));
        assert_eq!(op(BinaryOp::Shr, IntTy::U32, 0x8000_0000, 31), Ok(1));
        assert!(op(BinaryOp::Shr, IntTy::U32, 1, 32).is_err());
        assert_eq!(op(BinaryOp::BitAnd, IntTy::I8, -1, 0x0F), Ok(0x0F));
        assert_eq!(op(BinaryOp::BitOr, IntTy::I8, -128, 1), Ok(-127));
        assert_eq!(op(BinaryOp::BitXor, IntTy::U16, 0xF0F0, 0x00FF), Ok(0xF00F));
        assert_eq!(bit_not(IntTy::U8, &b(0)), b(255));
        assert_eq!(bit_not(IntTy::I32, &b(0)), b(-1));
        assert_eq!(wrap(IntTy::I8, &b(128)), b(-128));
        assert_eq!(wrap(IntTy::U16, &b(-1)), b(65535));
    }

    #[test]
    fn exhaustive_8_bit_against_a_model() {
        for t in [IntTy::U8, IntTy::I8] {
            for a in t.min()..=t.max() {
                for c in [t.min(), -1, 0, 1, 2, 7, t.max()].into_iter().filter(|c| t.contains(*c)) {
                    let fits = |v: i128| if t.contains(v) { Ok(v) } else { Err(()) };
                    assert_eq!(op(BinaryOp::Add, t, a, c).map_err(|_| ()), fits(a + c));
                    assert_eq!(op(BinaryOp::Sub, t, a, c).map_err(|_| ()), fits(a - c));
                    assert_eq!(op(BinaryOp::Mul, t, a, c).map_err(|_| ()), fits(a * c));
                    assert_eq!(op(BinaryOp::AddWrap, t, a, c), Ok(t.wrap(a + c)));
                    if c != 0 && !(t.signed() && a == t.min() && c == -1) {
                        assert_eq!(op(BinaryOp::Div, t, a, c), Ok(a / c));
                        assert_eq!(op(BinaryOp::Rem, t, a, c), Ok(a % c));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod aggregates;
