//! [0.2] Emission of the Core extensions of `kotowari/03-core.md` §6: payload enums and
//! binding patterns, tags and variant checks, ranges, heap places, loop exits, drops, the
//! heap and synchronisation intrinsics, tasks, locks and constant loans. These paths are
//! reached only for a program that uses a 0.2 construct (`profile::uses_02`).
//!
//! Union members are read only under a dominating tag test: a `VariantCheck`, the arm of a
//! `Switch`, or the explicit tag test in glue and equality helpers. Checked builds keep
//! `VariantCheck` (status 106) and `RangeCheck` (status 101). Release builds erase the
//! variant guard after proof replay and clamp range ends, as for bounds checks.
use super::Function;
use crate::{bad_core, unsupported, GenResult, Mode};
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Program-level state of the 0.2 paths, shared by every function of the unit.
#[derive(Default)]
pub(super) struct Extra {
    pub glue: crate::drop_glue::DropGlue,
    /// Task thunks by callee index.
    pub thunks: BTreeMap<u32, String>,
    pub integers: crate::bigint::Literals,
    /// Read-only constants by `Program.consts` index.
    pub consts: BTreeMap<u32, String>,
    pub heap: bool,
    /// `mk_vec_grow` is called.
    pub grow: bool,
    pub intrinsic_fault: bool,
    pub tasks: bool,
    pub locks: bool,
}

/// One enclosing `While` while its head and body are emitted.
pub(super) struct LoopFrame {
    site: Site,
    breaks: bool,
    continues: bool,
}

/// A place reached by a `Range` projection is not an lvalue but a slice descriptor value.
fn range_descriptor(slice: &str, base: &str, lo: &str, hi: &str) -> String {
    format!("(({slice}){{ .data = ({base}) + ({lo}), .len = ({hi}) - ({lo}) }})")
}

/// The element pointer of a vector, never null: the empty vector has no storage, and a
/// lent slice, like every 0.1 slice, points at a live object even when it is empty.
fn vector_data(element: &str, vector: &str) -> String {
    format!("(({vector}).ptr ? ({vector}).ptr : &({element}){{0}})")
}

impl Function<'_, '_> {
    /// The base type through refinements, for matching on aggregate shapes.
    fn shape(&self, ty: &Ty) -> Ty {
        ty.base(self.program).clone()
    }

    /// One projection of a 0.2 place. `Variant(k)` consumes the `Field(i)` that follows it.
    pub(super) fn project_02<'a>(
        &mut self,
        proj: &Proj,
        rest: &mut impl Iterator<Item = &'a Proj>,
        ty: Ty,
        expr: String,
        span: Span,
    ) -> GenResult<(Ty, String)> {
        let shape = self.shape(&ty);
        Ok(match (proj, &shape) {
            (Proj::Field(i), Ty::Struct(id)) => {
                let Some(TypeDef::Struct(s)) = self.program.types.get(id.index()) else {
                    return Err(bad_core(span, "field of unknown struct"));
                };
                let field = s.fields.get(*i as usize).ok_or_else(|| bad_core(span, "unknown field"))?;
                (field.ty.clone(), format!("{expr}.f{i}"))
            }
            (Proj::Index(_), Ty::Array(elem, 0)) => {
                ((**elem).clone(), format!("({}){{0}}", self.layout.name(elem, span)?))
            }
            (Proj::Index(i), Ty::Array(elem, _) | Ty::Slice(elem)) => {
                let (_, index) = self.slot(*i, span)?;
                ((**elem).clone(), format!("{expr}.data[{index}]"))
            }
            (Proj::Index(i), Ty::Vec(elem)) => {
                let (_, index) = self.slot(*i, span)?;
                ((**elem).clone(), format!("{expr}.ptr[{index}]"))
            }
            (Proj::Deref, Ty::Box(payload)) => ((**payload).clone(), format!("(*{expr})")),
            (Proj::Deref, Ty::Shared(payload)) => ((**payload).clone(), format!("({expr})->value")),
            (Proj::Variant(k), Ty::Enum(id)) => {
                let Some(TypeDef::Enum(e)) = self.program.types.get(id.index()) else {
                    return Err(bad_core(span, "variant of unknown enum"));
                };
                let Some(Proj::Field(i)) = rest.next() else {
                    return Err(bad_core(span, "a payload record is addressed only through a field"));
                };
                let field = e.payload(*k).get(*i as usize).ok_or_else(|| bad_core(span, "unknown payload field"))?;
                (field.clone(), format!("{expr}.u.v{k}.f{i}"))
            }
            (Proj::Variant(1), Ty::Option(payload)) => {
                let Some(Proj::Field(0)) = rest.next() else {
                    return Err(bad_core(span, "the Some payload is field 0"));
                };
                let text = if self.layout.niche(&shape) { expr } else { format!("{expr}.value") };
                ((**payload).clone(), text)
            }
            (Proj::Range(lo, hi), Ty::Array(elem, n)) => {
                let slice = Ty::Slice(elem.clone());
                let name = self.layout.name(&slice, span)?;
                let element = self.layout.name(elem, span)?;
                let (_, lo) = self.slot(*lo, span)?;
                let (_, hi) = self.slot(*hi, span)?;
                let base = if *n == 0 { format!("&({element}){{0}}") } else { format!("{expr}.data") };
                (slice, range_descriptor(&name, &base, &lo, &hi))
            }
            (Proj::Range(lo, hi), Ty::Slice(elem) | Ty::Vec(elem)) => {
                let slice = Ty::Slice(elem.clone());
                let name = self.layout.name(&slice, span)?;
                let element = self.layout.name(elem, span)?;
                let (_, lo) = self.slot(*lo, span)?;
                let (_, hi) = self.slot(*hi, span)?;
                let base = if matches!(shape, Ty::Vec(_)) { vector_data(&element, &expr) } else { format!("({expr}).data") };
                (slice, range_descriptor(&name, &base, &lo, &hi))
            }
            _ => return Err(bad_core(span, "invalid place projection")),
        })
    }

    /// The element pointer and length of an array, slice, vector or range place.
    pub(super) fn slice_parts(&mut self, place: &Place, span: Span) -> GenResult<(Ty, String, String)> {
        let (ty, expr) = self.place(place, span)?;
        Ok(match self.shape(&ty) {
            Ty::Array(elem, 0) => {
                let element = self.layout.name(&elem, span)?;
                (*elem, format!("&({element}){{0}}"), "UINT64_C(0)".to_owned())
            }
            Ty::Array(elem, n) => (*elem, format!("{expr}.data"), format!("UINT64_C({n})")),
            Ty::Slice(elem) => (*elem, format!("({expr}).data"), format!("({expr}).len")),
            Ty::Vec(elem) => (*elem, format!("({expr}).ptr"), format!("({expr}).len")),
            _ => return Err(bad_core(span, "expected an array, slice or vector place")),
        })
    }

    /// The variant index held by an enum or `Option` value, as a `uint32_t` expression.
    fn tag_of(&self, ty: &Ty, value: &str, span: Span) -> GenResult<String> {
        match self.shape(ty) {
            Ty::Option(_) if self.layout.niche(ty) => Ok(format!("((uint32_t)(({value}) != 0))")),
            Ty::Option(_) => Ok(format!("((uint32_t)({value}).tag)")),
            Ty::Enum(_) => Ok(format!("({value}).tag")),
            _ => Err(bad_core(span, "tag of a value that is not an enum or Option")),
        }
    }

    /// `Some(value)` and `None` at an `Option` type.
    pub(super) fn some(&mut self, ty: &Ty, value: &str, span: Span) -> GenResult<String> {
        if self.layout.niche(ty) {
            return Ok(value.to_owned());
        }
        let name = self.layout.name(ty, span)?;
        Ok(format!("({name}){{ .tag = 1, .value = {value} }}"))
    }

    fn none(&mut self, ty: &Ty, span: Span) -> GenResult<String> {
        let name = self.layout.name(ty, span)?;
        Ok(format!("({name}){{0}}"))
    }

    pub(super) fn tag_test(&self, ty: &Ty, value: &str, variant: u32, span: Span) -> GenResult<String> {
        Ok(match self.shape(ty) {
            Ty::Option(_) if self.layout.niche(ty) => {
                if variant == 0 { format!("!({value})") } else { format!("(({value}) != 0)") }
            }
            Ty::Option(_) => {
                if variant == 0 { format!("!({value}).tag") } else { format!("({value}).tag") }
            }
            Ty::Enum(_) => format!("({value}).tag == UINT32_C({variant})"),
            _ => return Err(bad_core(span, "variant pattern on a value that is not an enum or Option")),
        })
    }

    /// Initialise the bind locals of a `Bind` arm and drop the unbound payload fields of a
    /// moved scrutinee.
    pub(super) fn bind_payload(
        &mut self,
        scrutinee: &Operand,
        ty: &Ty,
        value: &str,
        variant: u32,
        binds: &[Option<LocalId>],
        span: Span,
    ) -> GenResult<()> {
        let shape = self.shape(ty);
        let fields: Vec<(Ty, String)> = match &shape {
            Ty::Enum(id) => {
                let Some(TypeDef::Enum(e)) = self.program.types.get(id.index()) else {
                    return Err(bad_core(span, "pattern on unknown enum"));
                };
                e.payload(variant)
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (t.clone(), format!("({value}).u.v{variant}.f{i}")))
                    .collect()
            }
            Ty::Option(payload) if variant == 1 => {
                let text = if self.layout.niche(&shape) { format!("({value})") } else { format!("({value}).value") };
                vec![((**payload).clone(), text)]
            }
            Ty::Option(_) => vec![],
            _ => return Err(bad_core(span, "binding pattern on a value that is not an enum or Option")),
        };
        if binds.len() != fields.len() {
            return Err(bad_core(span, "binding pattern arity differs from the variant's payload"));
        }
        // A managed scrutinee keeps its payload, whichever way Core reads it.
        let managed = crate::bigint::managed(self.program, ty);
        let moved = matches!(scrutinee, Operand::Move(_)) && !managed;
        for ((field_ty, field), bind) in fields.iter().zip(binds) {
            match bind {
                Some(local) => {
                    let (_, target) = self.slot(*local, span)?;
                    if !moved {
                        if let Some(keep) = self.extra.glue.keep(self.layout, field_ty, field, span)? {
                            self.out.line(keep);
                        }
                    }
                    self.vacate(field_ty, &target, span)?;
                    self.out.line(format!("{target} = {field};"));
                }
                None if moved => {
                    if let Some(release) = self.extra.glue.release(self.layout, field_ty, field, span)? {
                        self.out.line(release);
                    }
                }
                None => {}
            }
        }
        Ok(())
    }

    /// The 0.2 right-hand sides. Returns `None` when the value is not a single expression
    /// and the statement has been emitted.
    pub(super) fn rvalue_02(&mut self, dst_ty: &Ty, target: &str, rv: &Rvalue, stmt: &Stmt) -> GenResult<Option<String>> {
        let span = stmt.span;
        Ok(Some(match rv {
            Rvalue::Tag(place) => {
                let (ty, value) = self.place(place, span)?;
                self.tag_of(&ty, &value, span)?
            }
            Rvalue::Unpack(operand) => {
                let (_, owner) = self.operand(operand, span)?;
                format!("({owner}).f0")
            }
            Rvalue::Unbox(operand) => {
                let (ty, boxed) = self.operand(operand, span)?;
                let Ty::Box(payload) = self.shape(&ty) else {
                    return Err(bad_core(span, "Unbox of a value that is not a Box"));
                };
                let p = self.layout.name(&payload, span)?;
                self.extra.heap = true;
                self.vacate(dst_ty, target, span)?;
                // Move the payload out, then release the box storage without the payload.
                self.out.line(format!("{target} = *{boxed};"));
                self.out.line(format!("mk_heap_free({boxed}, sizeof({p}), _Alignof({p}));"));
                return Ok(None);
            }
            Rvalue::Variant { ty, index, fields } if !fields.is_empty() => {
                let name = self.layout.name(&Ty::Enum(*ty), span)?;
                let values = self.owned_operands(fields, span)?;
                format!("({name}){{ .tag = UINT32_C({index}), .u = {{ .v{index} = {{ {} }} }} }}", values.join(", "))
            }
            Rvalue::Some(payload) if self.layout.niche(dst_ty) => self.operand(payload, span)?.1,
            _ => return Err(bad_core(span, "expected a 0.2 rvalue")),
        }))
    }

    /// The 0.2 statements.
    pub(super) fn statement_02(&mut self, stmt: &Stmt) -> GenResult<()> {
        let span = stmt.span;
        match &stmt.kind {
            StmtKind::Break { depth } | StmtKind::Continue { depth } => {
                let index = self
                    .loops
                    .len()
                    .checked_sub(1 + *depth as usize)
                    .ok_or_else(|| bad_core(span, "loop exit outside its loop"))?;
                let frame = &mut self.loops[index];
                let site = frame.site.0;
                if matches!(stmt.kind, StmtKind::Break { .. }) {
                    frame.breaks = true;
                    self.out.line(format!("goto mk_break_s{site};"));
                } else {
                    frame.continues = true;
                    self.out.line(format!("goto mk_continue_s{site};"));
                }
            }
            StmtKind::VariantCheck { place, variant } => {
                if self.mode == Mode::Checked {
                    let (ty, value) = self.place(place, span)?;
                    let tag = self.tag_of(&ty, &value, span)?;
                    self.fault(stmt, "variant", Some(format!("{tag} != UINT32_C({variant})")))?;
                }
            }
            StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                let (_, _, len) = self.slice_parts(place, span)?;
                let (_, lo) = self.operand(lo, span)?;
                let (_, hi) = self.operand(hi, span)?;
                let (_, lo_dst) = self.slot(*lo_dst, span)?;
                let (_, hi_dst) = self.slot(*hi_dst, span)?;
                if self.mode == Mode::Checked {
                    self.fault(stmt, "bounds", Some(format!("!(({lo}) <= ({hi}) && ({hi}) <= {len})")))?;
                    self.out.line(format!("{hi_dst} = {hi};"));
                    self.out.line(format!("{lo_dst} = {lo};"));
                } else {
                    // Defined ends even for an unproved input, as for BoundsCheck.
                    self.out.line(format!("{hi_dst} = ({hi}) <= {len} ? ({hi}) : {len};"));
                    self.out.line(format!("{lo_dst} = ({lo}) <= {hi_dst} ? ({lo}) : {hi_dst};"));
                }
            }
            StmtKind::Drop { place } => {
                let (ty, value) = self.place(place, span)?;
                if let Some(release) = self.extra.glue.release(self.layout, &ty, &value, span)? {
                    self.extra.heap = true;
                    self.out.line(release);
                }
            }
            StmtKind::Spawn { dst, callee, args } => self.spawn(*dst, *callee, args, span)?,
            StmtKind::WithLock { dst, mutex, callee, args } => self.with_lock(*dst, mutex, *callee, args, span)?,
            _ => return Err(bad_core(span, "expected a 0.2 statement")),
        }
        Ok(())
    }

    /// A `While` with `goto` targets for the `Break` and `Continue` statements that name it.
    pub(super) fn loop_02(&mut self, site: Site, head: &Block, cond: &Operand, body: &Block, span: Span) -> GenResult<()> {
        self.loops.push(LoopFrame { site, breaks: false, continues: false });
        self.out.begin("for (;;)");
        let result = (|| {
            self.block(head)?;
            let (_, condition) = self.operand(cond, span)?;
            self.out.line(format!("if (!({condition})) break;"));
            self.block(body)
        })();
        let frame = self.loops.pop().expect("pushed above");
        result?;
        if frame.continues {
            self.out.line(format!("mk_continue_s{}: ;", site.0));
        }
        self.out.end();
        if frame.breaks {
            self.out.line(format!("mk_break_s{}: ;", site.0));
        }
        Ok(())
    }

    /// The value of a call argument at a formal of type `formal`.
    pub(super) fn loan_02(&mut self, arg: &Arg, formal: &Ty, span: Span) -> GenResult<String> {
        match arg {
            Arg::Const(n) => self.constant_loan(*n, formal, span),
            Arg::Shared(p) | Arg::Mut(p) => {
                let (source, place) = self.place(p, span)?;
                let formal_shape = self.shape(formal);
                match (self.shape(&source), &formal_shape) {
                    (Ty::Array(element, n), Ty::Slice(_)) => {
                        let descriptor = self.layout.name(&formal_shape, span)?;
                        let ptr = if n == 0 {
                            format!("&({}){{0}}", self.layout.name(&element, span)?)
                        } else {
                            format!("{place}.data")
                        };
                        Ok(format!("&({descriptor}){{ .data = {ptr}, .len = UINT64_C({n}) }}"))
                    }
                    // A vector lent at a slice formal lends its elements (unsizing).
                    (Ty::Vec(element), Ty::Slice(_)) => {
                        let descriptor = self.layout.name(&formal_shape, span)?;
                        let data = vector_data(&self.layout.name(&element, span)?, &place);
                        Ok(format!("&({descriptor}){{ .data = {data}, .len = ({place}).len }}"))
                    }
                    _ => Ok(format!("&({place})")),
                }
            }
            Arg::Value(o) => Ok(self.operand(o, span)?.1),
            Arg::Scratch(_) => Err(bad_core(span, "scratch workspace in a 0.2 loan position")),
        }
    }

    /// Store package constant `n` once in read-only data as `mk_const{n}`; its type.
    fn register_constant(&mut self, n: u32, as_slice: bool, span: Span) -> GenResult<Ty> {
        let def = self
            .program
            .consts
            .get(n as usize)
            .ok_or_else(|| bad_core(span, "unknown package constant"))?;
        let ty = def.ty.clone();
        // Empty slice loans use a zero-length descriptor without reading
        // the backing array. A separate array loan still needs its object.
        let empty_slice = as_slice && matches!(ty.base(self.program), Ty::Array(_, 0));
        if !empty_slice && !self.extra.consts.contains_key(&n) {
            let name = self.layout.name(&ty, span)?;
            let mut declaration = format!("static const {name} mk_const{n} = ");
            self.constant(&def.value, &ty, span, &mut declaration)?;
            declaration.push_str(";\n");
            self.extra.consts.insert(n, declaration);
        }
        Ok(ty)
    }

    /// The data pointer and length of a lent byte-array constant, for a host operation.
    pub(super) fn constant_bytes(&mut self, n: u32, span: Span) -> GenResult<(String, String)> {
        match self.register_constant(n, true, span)?.base(self.program) {
            Ty::Array(_, 0) => Ok(("(const uint8_t *)0".to_owned(), "UINT64_C(0)".to_owned())),
            Ty::Array(_, len) => Ok((format!("mk_const{n}.data"), format!("UINT64_C({len})"))),
            _ => Err(bad_core(span, "a host operation borrows a byte-array constant")),
        }
    }

    /// The data pointer and length of an array constant lent as a slice of any element type,
    /// for an intrinsic that reads it in place (`vec_extend_from_slice`).
    fn constant_slice(&mut self, n: u32, span: Span) -> GenResult<(String, String)> {
        match self.register_constant(n, true, span)?.base(self.program) {
            Ty::Array(element, 0) => {
                let element = self.layout.name(&element, span)?;
                Ok((format!("&({element}){{0}}"), "UINT64_C(0)".to_owned()))
            }
            Ty::Array(_, len) => Ok((format!("mk_const{n}.data"), format!("UINT64_C({len})"))),
            _ => Err(bad_core(span, "a slice loan of a constant that is not an array")),
        }
    }

    /// `Arg::Const(n)`: a shared loan of package constant `n`.
    fn constant_loan(&mut self, n: u32, formal: &Ty, span: Span) -> GenResult<String> {
        let as_slice = matches!(self.shape(formal), Ty::Slice(_));
        let ty = self.register_constant(n, as_slice, span)?;
        let name = self.layout.name(&ty, span)?;
        match (self.shape(&ty), self.shape(formal)) {
            (Ty::Array(element, len), formal_shape @ Ty::Slice(_)) => {
                let descriptor = self.layout.name(&formal_shape, span)?;
                let element_name = self.layout.name(&element, span)?;
                let ptr = if len == 0 { format!("&({element_name}){{0}}") } else { format!("({element_name} *)mk_const{n}.data") };
                Ok(format!("&({descriptor}){{ .data = {ptr}, .len = UINT64_C({len}) }}"))
            }
            // Internal signatures predate const qualification; Core forbids writes through a
            // shared loan, so the object is only read.
            _ => Ok(format!("({name} *)&mk_const{n}")),
        }
    }

    /// Append to the pending declaration. No partial initializer is published on error.
    fn constant(&mut self, value: &Spec, ty: &Ty, span: Span, out: &mut String) -> GenResult<()> {
        let shape = ty.base(self.program);
        let unsupported_value = || unsupported(span, "this constant value in read-only data");
        match (&value.kind, shape) {
            (SpecKind::Coerce(inner) | SpecKind::Lift(inner), _) => return self.constant(inner, ty, span, out),
            (SpecKind::Unit, _) => out.push_str("{0}"),
            (SpecKind::Bool(b), Ty::Bool) => out.push(if *b { '1' } else { '0' }),
            (SpecKind::Int(text), Ty::Int(t)) => {
                out.push_str(&crate::integer::literal(*t, text).ok_or_else(|| bad_core(span, "invalid integer constant"))?);
            }
            (SpecKind::Int(text), Ty::BigInt | Ty::BigUint) => out.push_str(&self.extra.integers.initializer(text, span)?),
            (SpecKind::IntMin(t), Ty::Int(_)) => out.push_str(&crate::integer::literal(*t, &t.min_big().to_string()).ok_or_else(unsupported_value)?),
            (SpecKind::IntMax(t), Ty::Int(_)) => out.push_str(&crate::integer::literal(*t, &t.max_big().to_string()).ok_or_else(unsupported_value)?),
            (SpecKind::Variant(_, index, payload), Ty::Enum(id)) => {
                if payload.is_empty() {
                    write!(out, "{{ .tag = UINT32_C({index}) }}").expect("String write");
                } else {
                    let Some(TypeDef::Enum(e)) = self.program.types.get(id.index()) else {
                        return Err(bad_core(span, "constant of an unknown enum"));
                    };
                    write!(out, "{{ .tag = UINT32_C({index}), .u = {{ .v{index} = {{ ").expect("String write");
                    for (i, (field, t)) in payload.iter().zip(e.payload(*index)).enumerate() {
                        if i != 0 { out.push_str(", "); }
                        self.constant(field, t, span, out)?;
                    }
                    out.push_str(" } } }");
                }
            }
            (SpecKind::Struct(_, fields), Ty::Struct(id)) => {
                let Some(TypeDef::Struct(s)) = self.program.types.get(id.index()) else {
                    return Err(bad_core(span, "constant of an unknown struct"));
                };
                if fields.is_empty() {
                    out.push_str("{0}");
                } else {
                    out.push_str("{ ");
                    for (i, (field, def)) in fields.iter().zip(&s.fields).enumerate() {
                        if i != 0 { out.push_str(", "); }
                        self.constant(field, &def.ty, span, out)?;
                    }
                    out.push_str(" }");
                }
            }
            (SpecKind::Array(items) | SpecKind::SeqLit(items), Ty::Array(element, n)) => {
                if items.len() != *n as usize {
                    return Err(bad_core(span, "constant array length differs from its type"));
                }
                if items.is_empty() {
                    out.push_str("{0}");
                } else {
                    out.push_str("{ .data = { ");
                    for (i, item) in items.iter().enumerate() {
                        if i != 0 { out.push_str(", "); }
                        self.constant(item, element, span, out)?;
                    }
                    out.push_str(" } }");
                }
            }
            (SpecKind::Repeat(item, len), Ty::Array(element, n)) => {
                if len != n {
                    return Err(bad_core(span, "constant array length differs from its type"));
                }
                if *n == 0 {
                    out.push_str("{0}");
                } else {
                    out.push_str("{ .data = { ");
                    let start = out.len();
                    self.constant(item, element, span, out)?;
                    let end = out.len();
                    // A short repeat expression can stand for a large initializer.
                    // Reserve its expansion once, including the trailing braces.
                    let too_large = || unsupported(span, "constant initializer too large for C emission");
                    let extra = (end - start + 2).checked_mul((*n - 1) as usize)
                        .and_then(|size| size.checked_add(4)).ok_or_else(too_large)?;
                    out.try_reserve(extra).map_err(|_| too_large())?;
                    for _ in 1..*n {
                        out.push_str(", ");
                        out.extend_from_within(start..end);
                    }
                    out.push_str(" } }");
                }
            }
            (SpecKind::Some(item), Ty::Option(payload)) if !self.layout.niche(shape) => {
                out.push_str("{ .tag = 1, .value = ");
                self.constant(item, payload, span, out)?;
                out.push_str(" }");
            }
            (SpecKind::None, Ty::Option(_)) => out.push_str("{0}"),
            _ => return Err(unsupported_value()),
        }
        Ok(())
    }

    fn spawn(&mut self, dst: LocalId, callee: FnId, args: &[Operand], span: Span) -> GenResult<()> {
        let f = self.program.fns.get(callee.index()).ok_or_else(|| bad_core(span, "unknown spawn callee"))?;
        if f.intrinsic.is_some() || f.params.len() != args.len() || f.params.iter().any(|p| p.mode != ParamMode::Value) {
            return Err(bad_core(span, "a spawned function takes exactly its value arguments"));
        }
        self.extra.heap = true;
        self.extra.tasks = true;
        let ret = self.layout.name(&f.ret, span)?;
        let block = format!("mk_task{}", callee.0);
        let mut members = Vec::new();
        let mut types = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let ty = f.locals[p.local.index()].ty.clone();
            members.push(format!("{} a{i};", self.layout.name(&ty, span)?));
            types.push(ty);
        }
        if !self.extra.thunks.contains_key(&callee.0) {
            let mut thunk = String::new();
            if !members.is_empty() {
                writeln!(thunk, "typedef struct {{ {} }} {block};", members.join(" ")).expect("String write");
            }
            writeln!(thunk, "static void mk_task_entry{}(void *block, void *ret) {{", callee.0).expect("String write");
            let actuals: Vec<_> = (0..members.len()).map(|i| format!("args.a{i}")).collect();
            if members.is_empty() {
                thunk.push_str("    (void)block;\n");
            } else {
                // Take the arguments out of the block, which the task owns, then release it.
                writeln!(thunk, "    {block} args = *({block} *)block;").expect("String write");
                writeln!(thunk, "    mk_heap_free(block, sizeof({block}), _Alignof({block}));").expect("String write");
            }
            writeln!(thunk, "    {ret} result = mk_fn{}({});", callee.0, actuals.join(", ")).expect("String write");
            for (ty, actual) in types.iter().zip(&actuals) {
                // The callee borrowed the block's copies.
                if crate::bigint::managed(self.program, ty) {
                    if let Some(release) = self.extra.glue.release(self.layout, ty, actual, span)? {
                        writeln!(thunk, "    {release}").expect("String write");
                    }
                }
            }
            thunk.push_str("    memcpy(ret, &result, sizeof result);\n}\n");
            self.extra.thunks.insert(callee.0, thunk);
        }
        let values = args.iter().map(|a| self.operand(a, span).map(|(_, v)| v)).collect::<GenResult<Vec<_>>>()?;
        let (dst_ty, target) = self.slot(dst, span)?;
        let dst_ty = dst_ty.clone();
        self.out.begin("");
        self.out.line("uint64_t task = 0;");
        if members.is_empty() {
            self.out.line(format!("task = mk_rt_spawn(mk_task_entry{}, 0, sizeof({ret}));", callee.0));
        } else {
            self.out.line(format!("{block} *block = mk_heap_alloc(sizeof({block}), _Alignof({block}));"));
            self.out.begin("if (block)");
            for (i, (arg, v)) in args.iter().zip(&values).enumerate() {
                self.own(arg, span)?;
                self.out.line(format!("block->a{i} = {v};"));
            }
            self.out.line(format!("task = mk_rt_spawn(mk_task_entry{}, block, sizeof({ret}));", callee.0));
            // On failure the caller still owns the block and the moved arguments in it.
            self.out.begin("if (!task)");
            for (i, ty) in types.iter().enumerate() {
                if let Some(release) = self.extra.glue.release(self.layout, ty, &format!("block->a{i}"), span)? {
                    self.out.line(release);
                }
            }
            self.out.line(format!("mk_heap_free(block, sizeof({block}), _Alignof({block}));"));
            self.out.end();
            self.out.end();
            let mut releases = Vec::new();
            for ((arg, ty), v) in args.iter().zip(&types).zip(&values) {
                if matches!(arg, Operand::Move(_)) && !crate::bigint::managed(self.program, ty) {
                    if let Some(release) = self.extra.glue.release(self.layout, ty, v, span)? {
                        releases.push(release);
                    }
                }
            }
            if !releases.is_empty() {
                self.out.begin("else");
                for release in releases {
                    self.out.line(release);
                }
                self.out.end();
            }
        }
        let some = self.some(&dst_ty, "task", span)?;
        let none = self.none(&dst_ty, span)?;
        self.out.line(format!("{target} = task ? {some} : {none};"));
        self.out.end();
        Ok(())
    }

    fn with_lock(&mut self, dst: Option<LocalId>, mutex: &Place, callee: FnId, args: &[Arg], span: Span) -> GenResult<()> {
        let f = self.program.fns.get(callee.index()).ok_or_else(|| bad_core(span, "unknown lock callee"))?;
        let params: Vec<_> = f.params.iter().filter(|p| p.mode != ParamMode::Ghost).copied().collect();
        if f.intrinsic.is_some() || params.len() != args.len() + 1 || params[0].mode != ParamMode::RefMut {
            return Err(bad_core(span, "a lock callee takes the content exclusively, then its arguments"));
        }
        let (ty, cell) = self.place(mutex, span)?;
        if !matches!(self.shape(&ty), Ty::Mutex(_)) {
            return Err(bad_core(span, "WithLock on a place that is not a Mutex"));
        }
        self.extra.tasks = true;
        self.extra.locks = true;
        let mut actuals = vec![format!("&({cell}).value")];
        for (arg, param) in args.iter().zip(&params[1..]) {
            let formal = f.locals[param.local.index()].ty.clone();
            actuals.push(self.loan_02(arg, &formal, span)?);
        }
        let call = format!("mk_fn{}({})", callee.0, actuals.join(", "));
        // A lock body never blocks (D-188): the task that locks is the one that unlocks.
        self.out.line(format!("mk_rt_lock(&({cell}).lock);"));
        let target = match dst {
            Some(d) => Some(self.slot(d, span)?.1),
            None => None,
        };
        self.deliver(target.as_deref(), &f.ret, &call, span)?;
        self.out.line(format!("mk_rt_unlock(&({cell}).lock);"));
        Ok(())
    }

    /// Calls of `print_bytes`, `eprint_bytes` and of the `Heap` and `Sync` records.
    pub(super) fn intrinsic_02(&mut self, op: Intrinsic, f: &Func, dst: Option<LocalId>, args: &[Arg], span: Span) -> GenResult<()> {
        let target = match dst {
            Some(d) => Some(self.slot(d, span)?.1),
            None => None,
        };
        // Every intrinsic result is owned. A managed one replaces the value of its slot, which
        // its expression can still read.
        let managed = if crate::bigint::managed(self.program, &f.ret) {
            let slot = target.as_deref().unwrap_or("fresh");
            let release = self.extra.glue.release(self.layout, &f.ret, slot, span)?;
            Some((self.layout.name(&f.ret, span)?, release.unwrap_or_default()))
        } else {
            None
        };
        let assign = |value: String| match (&target, &managed) {
            (Some(t), Some((name, release))) => format!("{{ {name} fresh = {value}; {release} {t} = fresh; }}"),
            (None, Some((name, release))) => format!("{{ {name} fresh = {value}; {release} }}"),
            (Some(t), None) => format!("{t} = {value};"),
            (None, None) => format!("(void)({value});"),
        };
        let param_ty = |k: usize| -> GenResult<Ty> {
            f.params
                .get(k)
                .map(|p| f.locals[p.local.index()].ty.clone())
                .ok_or_else(|| bad_core(span, "intrinsic record without its parameters"))
        };
        let arity = f.params.len();
        if args.len() != arity {
            return Err(bad_core(span, "intrinsic call arity mismatch"));
        }
        match op {
            Intrinsic::PrintBigInt | Intrinsic::PrintBigUint => {
                let [Arg::Value(value)] = args else { return Err(bad_core(span, "expected a big integer argument")) };
                let (_, n) = self.operand(value, span)?;
                self.out.line(format!("mk_big_print(stdout, {n});"));
                Ok(())
            }
            Intrinsic::PrintBytes | Intrinsic::EprintBytes => {
                let (data, len) = match args {
                    [Arg::Shared(p)] => {
                        let (_, data, len) = self.slice_parts(p, span)?;
                        (data, len)
                    }
                    [Arg::Const(n)] => self.constant_bytes(*n, span)?,
                    _ => return Err(bad_core(span, "print_bytes takes one shared loan")),
                };
                let stream = if op == Intrinsic::PrintBytes { "stdout" } else { "stderr" };
                self.out.line(format!("if ({len}) (void)fwrite({data}, 1, (size_t){len}, {stream});"));
                Ok(())
            }
            Intrinsic::Heap(op) => self.heap_op(op, f, &param_ty, args, &assign, span),
            Intrinsic::Sync(op) => self.sync_op(op, f, &param_ty, args, target.as_deref(), &assign, span),
            _ => Err(bad_core(span, "expected a 0.2 console, heap or synchronisation intrinsic")),
        }
    }

    /// An argument that the intrinsic stores.
    fn stored_arg(&mut self, arg: &Arg, span: Span) -> GenResult<String> {
        if let Arg::Value(o) = arg {
            self.own(o, span)?;
        }
        self.value_arg(arg, span)
    }

    fn value_arg(&mut self, arg: &Arg, span: Span) -> GenResult<String> {
        match arg {
            Arg::Value(o) => Ok(self.operand(o, span)?.1),
            _ => Err(bad_core(span, "expected a value argument")),
        }
    }

    fn loan_arg(&mut self, arg: &Arg, span: Span) -> GenResult<(Ty, String)> {
        match arg {
            Arg::Shared(p) | Arg::Mut(p) => self.place(p, span),
            _ => Err(bad_core(span, "expected a loan argument")),
        }
    }

    fn element(&self, ty: &Ty, span: Span) -> GenResult<Ty> {
        match self.shape(ty) {
            Ty::Vec(t) | Ty::Slice(t) | Ty::Box(t) | Ty::Shared(t) | Ty::Task(t) | Ty::Mutex(t) | Ty::Atomic(t) => Ok(*t),
            _ => Err(bad_core(span, "intrinsic record parameter of an unexpected type")),
        }
    }

    fn guard(&mut self, violated: String) {
        self.extra.intrinsic_fault = true;
        self.out.line(format!("if ({violated}) mk_intrinsic_fault();"));
    }

    #[allow(clippy::too_many_arguments)]
    fn heap_op(
        &mut self,
        op: HeapOp,
        f: &Func,
        param_ty: &dyn Fn(usize) -> GenResult<Ty>,
        args: &[Arg],
        assign: &dyn Fn(String) -> String,
        span: Span,
    ) -> GenResult<()> {
        use HeapOp::*;
        self.extra.heap = true;
        match op {
            VecEnvCopy => {
                let (_, v) = self.loan_arg(&args[0], span)?;
                let copy = if self.test_process { "mk_test_vec_env_copy" } else { "mk_vec_env_copy" };
                self.out.line(assign(format!("{copy}(({v}).ptr, ({v}).cap, &({v}).len)")));
            }
            EnvLookup => {
                let mut parts = Vec::new();
                for arg in args {
                    let (data, len) = match arg {
                        Arg::Shared(place) | Arg::Mut(place) => {
                            let (_, data, len) = self.slice_parts(place, span)?;
                            (data, len)
                        }
                        Arg::Const(n) => self.constant_bytes(*n, span)?,
                        _ => return Err(bad_core(span, "env_lookup expects three byte loans")),
                    };
                    parts.extend([data, len]);
                }
                self.out.line(assign(format!("mk_env_lookup({})", parts.join(", "))));
            }
            VecNew => {
                let name = self.layout.name(&f.ret, span)?;
                self.out.line(assign(format!("({name}){{0}}")));
            }
            VecTryReserve => {
                let t = self.element(&param_ty(0)?, span)?;
                let p = self.layout.name(&t, span)?;
                let (_, v) = self.loan_arg(&args[0], span)?;
                let n = self.value_arg(&args[1], span)?;
                self.extra.grow = true;
                self.out.begin("");
                self.out.line("uint8_t ok;");
                self.out.line(format!("({v}).ptr = mk_vec_grow(({v}).ptr, ({v}).len, &({v}).cap, {n}, sizeof({p}), _Alignof({p}), &ok);"));
                self.out.line(assign("ok".to_owned()));
                self.out.end();
            }
            VecPush => {
                let (_, v) = self.loan_arg(&args[0], span)?;
                self.out.begin("");
                self.guard(format!("({v}).len >= ({v}).cap"));
                let x = self.stored_arg(&args[1], span)?;
                self.out.line(format!("({v}).ptr[({v}).len] = {x};"));
                self.out.line(format!("({v}).len += 1;"));
                self.out.end();
            }
            VecPop => {
                let (_, v) = self.loan_arg(&args[0], span)?;
                let some = self.some(&f.ret, &format!("({v}).ptr[({v}).len]"), span)?;
                let none = self.none(&f.ret, span)?;
                self.out.begin(&format!("if (({v}).len)"));
                self.out.line(format!("({v}).len -= 1;"));
                self.out.line(assign(some));
                self.out.end();
                self.out.begin("else");
                self.out.line(assign(none));
                self.out.end();
            }
            VecInsert => {
                let t = self.element(&param_ty(0)?, span)?;
                let p = self.layout.name(&t, span)?;
                let (_, v) = self.loan_arg(&args[0], span)?;
                let i = self.value_arg(&args[1], span)?;
                self.out.begin("");
                self.out.line(format!("uint64_t at = {i};"));
                self.guard(format!("at > ({v}).len || ({v}).len >= ({v}).cap"));
                let x = self.stored_arg(&args[2], span)?;
                self.out.line(format!("memmove(&({v}).ptr[at + 1], &({v}).ptr[at], (size_t)(({v}).len - at) * sizeof({p}));"));
                self.out.line(format!("({v}).ptr[at] = {x};"));
                self.out.line(format!("({v}).len += 1;"));
                self.out.end();
            }
            VecRemove | VecSwapRemove => {
                let t = self.element(&param_ty(0)?, span)?;
                let p = self.layout.name(&t, span)?;
                let (_, v) = self.loan_arg(&args[0], span)?;
                let i = self.value_arg(&args[1], span)?;
                self.out.begin("");
                self.out.line(format!("uint64_t at = {i};"));
                self.guard(format!("at >= ({v}).len"));
                self.out.line(format!("{p} removed = ({v}).ptr[at];"));
                if op == VecRemove {
                    self.out.line(format!("memmove(&({v}).ptr[at], &({v}).ptr[at + 1], (size_t)(({v}).len - at - 1) * sizeof({p}));"));
                } else {
                    self.out.line(format!("({v}).ptr[at] = ({v}).ptr[({v}).len - 1];"));
                }
                self.out.line(format!("({v}).len -= 1;"));
                self.out.line(assign("removed".to_owned()));
                self.out.end();
            }
            VecTruncate => {
                let t = self.element(&param_ty(0)?, span)?;
                let (_, v) = self.loan_arg(&args[0], span)?;
                let n = self.value_arg(&args[1], span)?;
                let release = self.extra.glue.release(self.layout, &t, &format!("({v}).ptr[({v}).len]"), span)?;
                match release {
                    Some(release) => {
                        self.out.begin(&format!("while (({v}).len > {n})"));
                        self.out.line(format!("({v}).len -= 1;"));
                        self.out.line(release);
                        self.out.end();
                    }
                    None => self.out.line(format!("if ({n} < ({v}).len) ({v}).len = {n};")),
                }
            }
            VecExtendFromSlice => {
                let t = self.element(&param_ty(0)?, span)?;
                let p = self.layout.name(&t, span)?;
                let (_, v) = self.loan_arg(&args[0], span)?;
                // The source is a shared loan of a place or of a package constant (`&C`).
                let (data, len) = match &args[1] {
                    Arg::Shared(s) => {
                        let (_, data, len) = self.slice_parts(s, span)?;
                        (data, len)
                    }
                    Arg::Const(n) => self.constant_slice(*n, span)?,
                    _ => return Err(bad_core(span, "vec_extend_from_slice takes a shared slice")),
                };
                self.out.begin("");
                self.out.line(format!("uint64_t count = {len};"));
                self.guard(format!("count > ({v}).cap - ({v}).len"));
                self.out.line(format!("if (count) memcpy(&({v}).ptr[({v}).len], {data}, (size_t)count * sizeof({p}));"));
                if let Some(keep) = self.extra.glue.keep(self.layout, &t, &format!("({v}).ptr[({v}).len + i]"), span)? {
                    self.out.line(format!("for (uint64_t i = 0; i < count; ++i) {keep}"));
                }
                self.out.line(format!("({v}).len += count;"));
                self.out.end();
            }
            VecReverse | SliceSwap => {
                let Arg::Mut(s) = &args[0] else {
                    return Err(bad_core(span, "expected an exclusive slice loan"));
                };
                let (t, data, len) = self.slice_parts(s, span)?;
                let p = self.layout.name(&t, span)?;
                self.out.begin("");
                self.out.line(format!("{p} *items = {data};"));
                self.out.line(format!("uint64_t count = {len};"));
                if op == VecReverse {
                    self.out.begin("for (uint64_t i = 0; i < count / 2; ++i)");
                    self.out.line(format!("{p} held = items[i];"));
                    self.out.line("items[i] = items[count - 1 - i];");
                    self.out.line("items[count - 1 - i] = held;");
                    self.out.end();
                } else {
                    let i = self.value_arg(&args[1], span)?;
                    let j = self.value_arg(&args[2], span)?;
                    self.out.line(format!("uint64_t i = {i}, j = {j};"));
                    self.guard("i >= count || j >= count".to_owned());
                    self.out.line(format!("{p} held = items[i];"));
                    self.out.line("items[i] = items[j];");
                    self.out.line("items[j] = held;");
                }
                self.out.end();
            }
            VecCapacity => {
                let (_, v) = self.loan_arg(&args[0], span)?;
                self.out.line(assign(format!("({v}).cap")));
            }
            BoxTryNew | SharedTryNew => {
                let t = param_ty(0)?;
                let p = self.layout.name(&t, span)?;
                let x = self.value_arg(&args[0], span)?;
                let (storage, value) = if op == BoxTryNew {
                    (p.clone(), "*cell".to_owned())
                } else {
                    (format!("mk_rc_{p}"), "cell->value".to_owned())
                };
                self.out.begin("");
                self.out.line(format!("{storage} *cell = mk_heap_alloc(sizeof({storage}), _Alignof({storage}));"));
                self.out.begin("if (cell)");
                if op == SharedTryNew {
                    self.out.line("MK_ATOMIC_STORE(&cell->rc, 1);");
                }
                self.stored_arg(&args[0], span)?;
                self.out.line(format!("{value} = {x};"));
                self.out.end();
                // The argument was moved in: without storage it is released here.
                if crate::bigint::managed(self.program, &t) {
                    // Its own slot still owns it.
                } else if let (Arg::Value(Operand::Move(_)), Some(release)) =
                    (&args[0], self.extra.glue.release(self.layout, &t, &x, span)?)
                {
                    self.out.line(format!("else {release}"));
                }
                let some = self.some(&f.ret, "cell", span)?;
                let none = self.none(&f.ret, span)?;
                self.out.line(assign(format!("cell ? {some} : {none}")));
                self.out.end();
            }
            SharedClone => {
                let (_, s) = self.loan_arg(&args[0], span)?;
                self.out.line(format!("(void)MK_ATOMIC_FETCH_ADD(&({s})->rc, 1);"));
                self.out.line(assign(s));
            }
            MemReplace => {
                let (ty, place) = self.loan_arg(&args[0], span)?;
                let p = self.layout.name(&ty, span)?;
                self.out.begin("");
                self.out.line(format!("{p} previous = {place};"));
                let x = self.stored_arg(&args[1], span)?;
                self.out.line(format!("{place} = {x};"));
                self.out.line(assign("previous".to_owned()));
                self.out.end();
            }
            MemSwap => {
                let (ty, a) = self.loan_arg(&args[0], span)?;
                let (_, b) = self.loan_arg(&args[1], span)?;
                let p = self.layout.name(&ty, span)?;
                self.out.begin("");
                self.out.line(format!("{p} held = {a};"));
                self.out.line(format!("{a} = {b};"));
                self.out.line(format!("{b} = held;"));
                self.out.end();
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn sync_op(
        &mut self,
        op: SyncOp,
        f: &Func,
        param_ty: &dyn Fn(usize) -> GenResult<Ty>,
        args: &[Arg],
        target: Option<&str>,
        assign: &dyn Fn(String) -> String,
        span: Span,
    ) -> GenResult<()> {
        use SyncOp::*;
        if !matches!(op, MutexNew | MutexIntoInner) {
            self.extra.tasks = true;
        }
        match op {
            TaskJoin => {
                let t = self.value_arg(&args[0], span)?;
                let r = self.layout.name(&f.ret, span)?;
                self.out.begin("");
                self.out.line(format!("{r} joined;"));
                self.out.line(format!("mk_rt_join({t}, &joined);"));
                self.out.line(assign("joined".to_owned()));
                self.out.end();
            }
            TaskDetach => {
                let t = self.value_arg(&args[0], span)?;
                let r = self.element(&param_ty(0)?, span)?;
                let adapter = self.extra.glue.adapter(self.layout, &r, span)?;
                if adapter != "0" {
                    self.extra.heap = true;
                }
                self.out.line(format!("mk_rt_detach({t}, {adapter});"));
            }
            TaskCancel => {
                let (_, t) = self.loan_arg(&args[0], span)?;
                self.out.line(format!("mk_rt_cancel({t});"));
            }
            TaskYield => self.out.line("mk_rt_yield();"),
            TaskPark => {
                let d = self.value_arg(&args[0], span)?;
                let park = if self.test_world { "mk_test_rt_park" } else { "mk_rt_park" };
                self.out.line(assign(format!("(uint64_t){park}({d})")));
            }
            TaskUnpark => {
                let id = self.value_arg(&args[0], span)?;
                self.out.line(format!("mk_rt_unpark({id});"));
            }
            TaskCurrent => self.out.line(assign("mk_rt_current()".to_owned())),
            TaskId => {
                let (_, t) = self.loan_arg(&args[0], span)?;
                self.out.line(assign(format!("mk_rt_task_id({t})")));
            }
            RuntimeWorkers => self.out.line(assign("mk_rt_workers()".to_owned())),
            MutexNew => {
                let name = self.layout.name(&f.ret, span)?;
                let x = self.stored_arg(&args[0], span)?;
                self.out.line(assign(format!("({name}){{ .lock = {{0}}, .value = {x} }}")));
            }
            MutexIntoInner => {
                let m = self.value_arg(&args[0], span)?;
                self.out.line(assign(format!("({m}).value")));
            }
            AtomicNew => {
                let x = self.value_arg(&args[0], span)?;
                match target {
                    Some(d) => self.out.line(format!("MK_ATOMIC_STORE(&({d}).value, {x});")),
                    None => return Err(bad_core(span, "atomic_new without a destination")),
                }
            }
            AtomicLoad => {
                let (_, a) = self.loan_arg(&args[0], span)?;
                self.out.line(assign(format!("MK_ATOMIC_LOAD(&({a}).value)")));
            }
            AtomicStore => {
                let (_, a) = self.loan_arg(&args[0], span)?;
                let x = self.value_arg(&args[1], span)?;
                self.out.line(format!("MK_ATOMIC_STORE(&({a}).value, {x});"));
            }
            AtomicSwap => {
                let (_, a) = self.loan_arg(&args[0], span)?;
                let x = self.value_arg(&args[1], span)?;
                self.out.line(assign(format!("MK_ATOMIC_SWAP(&({a}).value, {x})")));
            }
            AtomicCompareExchange => {
                let (ty, a) = self.loan_arg(&args[0], span)?;
                let carrier = self.layout.name(&self.element(&ty, span)?, span)?;
                let e = self.value_arg(&args[1], span)?;
                let n = self.value_arg(&args[2], span)?;
                self.out.begin("");
                // The exchange writes the previous value to `expected` when it fails.
                self.out.line(format!("{carrier} expected = {e};"));
                self.out.line(format!("(void)MK_ATOMIC_CAS(&({a}).value, &expected, {n});"));
                self.out.line(assign("expected".to_owned()));
                self.out.end();
            }
            AtomicFetchAddWrap => {
                let (_, a) = self.loan_arg(&args[0], span)?;
                let x = self.value_arg(&args[1], span)?;
                self.out.line(assign(format!("MK_ATOMIC_FETCH_ADD(&({a}).value, {x})")));
            }
            AtomicIntoInner => {
                let a = self.value_arg(&args[0], span)?;
                self.out.line(assign(format!("MK_ATOMIC_LOAD(&({a}).value)")));
            }
        }
        Ok(())
    }
}
