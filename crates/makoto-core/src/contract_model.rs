//! A rooted, ghost-erased Core graph for reviewing the executable part of a contract.
//!
//! Start with validated Core. Number each table in order of discovery, never by
//! source identity. This preserves sharing and back edges (including recursion)
//! while keeping unrelated linked items out of the model. Inspect every branch
//! even if an optimizer would remove it. No inlining or execution is involved.

use crate::{
    pure_call_closure, Arg, Block, Callee, FieldDef, FnId, Func, LocalId, Operand, Param, ParamMode, Pattern,
    Place, Program, Proj, Rvalue, Site, Spec, SpecKind, StmtKind, Ty, TypeDef, TypeId,
};
use makoto_base::{digest, to_canonical, DigestKind, Span};
use serde::Serialize;
use std::collections::BTreeMap;

mod scalar;
pub use scalar::{scalar_model, ScalarFunction, ScalarModel, ScalarRegion};
mod control;
pub use control::{control_model, ControlFunction, ControlModel, ControlRegion};
mod state;
pub use state::{state_model, StateModel};
mod loops;
pub use loops::{loop_model, LoopModel, LoopRewrite};
mod reservations;
mod fusion;
pub use fusion::{fusion_model, fusion_model_with_failures, FusionModel, FusionRewrite};

/// Digest of [`contract_model_bytes`] in the Makoto Core domain, as 64 lowercase hex digits.
pub fn contract_model_digest(p: &Program, root: FnId) -> Option<String> {
    Some(digest(DigestKind::Core, &contract_model_bytes(p, root)?).to_hex())
}

/// Canonical JSON for the pure executable closure of `root` in a checked program.
/// Function zero is the entry. The model describes the computation, including
/// mutable loans and writes. It makes no termination or contract-satisfaction claim.
/// Ineligible closures and unsupported constant expressions have no model.
pub fn contract_model_bytes(p: &Program, root: FnId) -> Option<Vec<u8>> {
    if !pure_call_closure(p, root) {
        return None;
    }
    model_bytes(p, root, "makoto.contract-model.v1")
}

/// Identity for a checked learner that constructs a local output vector.
/// This is deliberately separate from the pure contract model. It binds
/// allocation and each concrete vector operation, including unused branches.
/// No host, task, scratch or other heap operation is eligible.
pub fn vector_model_digest(p: &Program, root: FnId) -> Option<String> {
    let bytes = vector_model_bytes(p, root)?;
    Some(digest(DigestKind::Core, &bytes).to_hex())
}

/// Canonical bytes of the checked executable closure, including local
/// vector operations. Use the bytes for exact equality without a hash assumption.
pub fn vector_model_bytes(p: &Program, root: FnId) -> Option<Vec<u8>> {
    model_bytes(p, root, "makoto.vector-model.v1")
}

fn model_bytes(p: &Program, root: FnId, format: &'static str) -> Option<Vec<u8>> {
    encode(model(p, root, format)?)
}

fn model(p: &Program, root: FnId, format: &'static str) -> Option<Model> {
    let mut ids = Ids::default();
    ids.fns.intern(root.0)?;
    let mut model = Model { format, fns: vec![], consts: vec![], types: vec![] };
    while let Some(&id) = ids.fns.order.get(model.fns.len()) {
        model.fns.push(ids.function(p.fns.get(id as usize)?)?);
    }
    // Arg::Const is a loan of an actual constant-table entry. Inlined
    // constants are already present in the statements as ordinary operands.
    while let Some(&id) = ids.consts.order.get(model.consts.len()) {
        let c = p.consts.get(id as usize)?;
        let mut ty = c.ty.clone();
        ids.ty(&mut ty)?;
        let mut value = c.value.clone();
        ids.literal(&mut value)?;
        model.consts.push(Constant { ty, value });
    }
    // Both functions and constants can introduce named types, and fields can
    // in turn refer to further types. Process the growing table to exhaustion.
    while let Some(&id) = ids.types.order.get(model.types.len()) {
        model.types.push(ids.layout(p.types.get(id as usize)?)?);
    }
    Some(model)
}

fn encode(model: Model) -> Option<Vec<u8>> {
    let value = serde_json::to_value(model).ok()?;
    Some(to_canonical(&value).ok()?.into_bytes())
}

#[derive(Serialize)]
struct Model {
    format: &'static str,
    fns: Vec<Function>,
    consts: Vec<Constant>,
    types: Vec<Layout>,
}

#[derive(Serialize)]
struct Function {
    params: Vec<Param>,
    ret: Ty,
    locals: Vec<Ty>,
    body: Block,
    #[serde(skip_serializing_if = "Option::is_none")]
    intrinsic: Option<crate::Intrinsic>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    effects: Vec<crate::Effect>,
}

#[derive(Serialize)]
struct Constant {
    ty: Ty,
    value: Spec,
}

// Keep the ordered field and variant labels so that exchanging two
// otherwise identical slots changes the reviewed interface. A refinement
// predicate is a separate proof obligation. Only its base is executable.
#[derive(Serialize)]
enum Layout {
    Struct { fields: Vec<FieldDef>, copy: bool, linear: bool },
    Enum { variants: Vec<String>, payloads: Vec<Vec<Ty>> },
    Refined(Ty),
}

#[derive(Default)]
struct Table {
    order: Vec<u32>,
    index: BTreeMap<u32, u32>,
}

impl Table {
    fn intern(&mut self, id: u32) -> Option<u32> {
        if let Some(index) = self.index.get(&id) {
            return Some(*index);
        }
        let index = u32::try_from(self.order.len()).ok()?;
        self.order.push(id);
        self.index.insert(id, index);
        Some(index)
    }
}

#[derive(Default)]
struct Ids {
    fns: Table,
    consts: Table,
    types: Table,
}

impl Ids {
    /// Further passes over a rooted model preserve its canonical table IDs.
    fn preserving(m: &Model) -> Option<Self> {
        let mut ids = Self::default();
        for (tab, count) in [
            (&mut ids.fns, m.fns.len()),
            (&mut ids.consts, m.consts.len()),
            (&mut ids.types, m.types.len()),
        ] {
            for i in 0..u32::try_from(count).ok()? {
                tab.intern(i)?;
            }
        }
        Some(ids)
    }

    fn named(&mut self, id: &mut TypeId) -> Option<()> {
        id.0 = self.types.intern(id.0)?;
        Some(())
    }

    fn ty(&mut self, ty: &mut Ty) -> Option<()> {
        match ty {
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => Some(()),
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => self.named(id),
            Ty::Array(elem, _)
            | Ty::Slice(elem)
            | Ty::Option(elem)
            | Ty::Box(elem)
            | Ty::Vec(elem)
            | Ty::Shared(elem) => self.ty(elem),
            Ty::MathInt
            | Ty::MathNat
            | Ty::Seq(_)
            | Ty::MathMap(..)
            | Ty::MathSet(_)
            | Ty::Mutex(_)
            | Ty::Atomic(_)
            | Ty::Task(_) => None,
        }
    }

    fn layout(&mut self, def: &TypeDef) -> Option<Layout> {
        Some(match def {
            TypeDef::Struct(s) => {
                let mut fields = s.fields.clone();
                for field in &mut fields {
                    self.ty(&mut field.ty)?;
                }
                Layout::Struct { fields, copy: s.copy, linear: s.linear }
            }
            TypeDef::Enum(e) => {
                let mut payloads = e.payloads.clone();
                if payloads.iter().all(Vec::is_empty) {
                    payloads.clear();
                }
                for ty in payloads.iter_mut().flatten() {
                    self.ty(ty)?;
                }
                Layout::Enum { variants: e.variants.clone(), payloads }
            }
            TypeDef::Refine(r) => {
                let mut base = r.base.clone();
                self.ty(&mut base)?;
                Layout::Refined(base)
            }
        })
    }

    fn literal(&mut self, value: &mut Spec) -> Option<()> {
        value.span = Span::DUMMY;
        self.ty(&mut value.ty)?;
        match &mut value.kind {
            SpecKind::Int(_) | SpecKind::Bool(_) | SpecKind::Unit | SpecKind::None => {}
            SpecKind::Some(x) | SpecKind::Coerce(x) | SpecKind::Repeat(x, _) => self.literal(x)?,
            SpecKind::Array(xs) => {
                for x in xs {
                    self.literal(x)?;
                }
            }
            SpecKind::Struct(id, fields) | SpecKind::Variant(id, _, fields) => {
                self.named(id)?;
                for field in fields {
                    self.literal(field)?;
                }
            }
            // In particular, never leave a reference to a spec function or binder.
            _ => return None,
        }
        Some(())
    }

    fn function(&mut self, f: &Func) -> Option<Function> {
        let mut locals = vec![];
        let mut slots = Slots::default();
        for local in &f.locals {
            if local.ghost {
                slots.0.push(None);
            } else {
                slots.0.push(Some(LocalId(u32::try_from(locals.len()).ok()?)));
                let mut ty = local.ty.clone();
                self.ty(&mut ty)?;
                locals.push(ty);
            }
        }
        let mut params = vec![];
        for mut param in f.params.iter().copied() {
            if param.mode != ParamMode::Ghost {
                slots.local(&mut param.local)?;
                params.push(param);
            }
        }
        let mut ret = f.ret.clone();
        self.ty(&mut ret)?;
        use crate::{Effect, HeapOp, Intrinsic};
        if f.partial || f.test || f.effects.iter().any(|e| *e != Effect::Alloc) {
            return None;
        }
        let mut body = match f.intrinsic {
            Some(Intrinsic::Heap(
                HeapOp::VecNew | HeapOp::VecTryReserve | HeapOp::VecPush
                | HeapOp::VecExtendFromSlice | HeapOp::VecCapacity | HeapOp::VecTruncate
                | HeapOp::VecReverse | HeapOp::VecPop,
            )) if f.body.is_none() => vec![],
            None => f.body.clone()?,
            _ => return None,
        };
        self.block(&mut slots, &mut body)?;
        Some(Function { params, ret, locals, body, intrinsic: f.intrinsic, effects: f.effects.clone() })
    }

    fn block(&mut self, slots: &mut Slots, block: &mut Block) -> Option<()> {
        block.retain(|s| !matches!(s.kind, StmtKind::Ghost(_)));
        for stmt in block {
            stmt.site = Site(0);
            stmt.span = Span::DUMMY;
            match &mut stmt.kind {
                StmtKind::Let { dst, rv } => {
                    slots.local(dst)?;
                    self.rvalue(slots, rv)?;
                }
                StmtKind::BoundsCheck { dst, index, place } => {
                    slots.local(dst)?;
                    slots.operand(index)?;
                    slots.place(place)?;
                }
                StmtKind::Assign { place, src } => {
                    slots.place(place)?;
                    slots.operand(src)?;
                }
                StmtKind::Call { dst, callee: Callee::Fn(id), args, ghost_args } => {
                    if let Some(dst) = dst {
                        slots.local(dst)?;
                    }
                    id.0 = self.fns.intern(id.0)?;
                    for arg in args {
                        match arg {
                            Arg::Value(value) => slots.operand(value)?,
                            Arg::Shared(place) | Arg::Mut(place) => slots.place(place)?,
                            Arg::Const(id) => *id = self.consts.intern(*id)?,
                            Arg::Scratch(_) => return None,
                        }
                    }
                    ghost_args.clear();
                }
                StmtKind::If { cond, then_block, else_block } => {
                    slots.operand(cond)?;
                    self.block(slots, then_block)?;
                    self.block(slots, else_block)?;
                }
                StmtKind::Switch { scrutinee, arms } => {
                    slots.operand(scrutinee)?;
                    for arm in arms {
                        match &mut arm.pattern {
                            Pattern::Some(Some(id)) => slots.local(id)?,
                            Pattern::Bind { binds, .. } => {
                                for id in binds.iter_mut().flatten() {
                                    slots.local(id)?;
                                }
                            }
                            Pattern::Some(None)
                            | Pattern::None
                            | Pattern::Variant(_)
                            | Pattern::Int(_)
                            | Pattern::Bool(_)
                            | Pattern::Wildcard => {}
                        }
                        self.block(slots, &mut arm.body)?;
                    }
                }
                StmtKind::While { head, cond, body, invariants, decreases, unroll } => {
                    self.block(slots, head)?;
                    slots.operand(cond)?;
                    self.block(slots, body)?;
                    invariants.clear();
                    decreases.clear();
                    *unroll = false;
                }
                StmtKind::Return { value } => {
                    if let Some(value) = value {
                        slots.operand(value)?;
                    }
                }
                StmtKind::VariantCheck { place, .. } | StmtKind::Drop { place } => slots.place(place)?,
                StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                    slots.place(place)?;
                    slots.operand(lo)?;
                    slots.operand(hi)?;
                    slots.local(lo_dst)?;
                    slots.local(hi_dst)?;
                }
                StmtKind::Unreachable | StmtKind::Break { .. } | StmtKind::Continue { .. } => {}
                StmtKind::Ghost(_) | StmtKind::Spawn { .. } | StmtKind::WithLock { .. } => return None,
            }
        }
        Some(())
    }

    fn rvalue(&mut self, slots: &mut Slots, rv: &mut Rvalue) -> Option<()> {
        match rv {
            Rvalue::Use(x)
            | Rvalue::Coerce(x)
            | Rvalue::Some(x)
            | Rvalue::Unbox(x)
            | Rvalue::Unpack(x)
            | Rvalue::Unary { arg: x, .. }
            | Rvalue::Cast { arg: x, .. }
            | Rvalue::Repeat { elem: x, .. } => slots.operand(x)?,
            Rvalue::Binary { lhs, rhs, .. } => {
                slots.operand(lhs)?;
                slots.operand(rhs)?;
            }
            Rvalue::Load(p) | Rvalue::Len(p) | Rvalue::Tag(p) => slots.place(p)?,
            Rvalue::Struct { ty, fields } | Rvalue::Variant { ty, fields, .. } => {
                self.named(ty)?;
                for field in fields {
                    slots.operand(field)?;
                }
            }
            Rvalue::Array(xs) => {
                for x in xs {
                    slots.operand(x)?;
                }
            }
            Rvalue::None => {}
        }
        Some(())
    }
}

/// Erasing ghost declarations changes the slot numbers of later executable
/// locals. An executable use of an erased or missing slot must fail closed.
#[derive(Default)]
struct Slots(Vec<Option<LocalId>>, Option<Vec<LocalId>>);

/// All executable slot occurrences, including destinations and projection
/// indices. Reuse the model traversal without following a called function.
pub(crate) fn executable_slots(f: &Func, stmt: &crate::Stmt) -> Option<Vec<LocalId>> {
    let mut trace = Slots(
        (0..f.locals.len()).map(|i| Some(LocalId(i as u32))).collect(),
        Some(vec![]),
    );
    Ids::default().block(&mut trace, &mut vec![stmt.clone()])?;
    trace.1
}

impl Slots {
    fn local(&mut self, id: &mut LocalId) -> Option<()> {
        // Record original IDs in visit order before renaming, including implicit uses.
        if let Some(uses) = &mut self.1 {
            uses.push(*id);
        }
        *id = self.0.get(id.index()).copied().flatten()?;
        Some(())
    }

    fn operand(&mut self, operand: &mut Operand) -> Option<()> {
        match operand {
            Operand::Copy(id) | Operand::Move(id) => self.local(id),
            Operand::Const(_) => Some(()),
        }
    }

    fn place(&mut self, place: &mut Place) -> Option<()> {
        self.local(&mut place.local)?;
        for projection in &mut place.proj {
            match projection {
                Proj::Index(i) => self.local(i)?,
                Proj::Range(lo, hi) => {
                    self.local(lo)?;
                    self.local(hi)?;
                }
                Proj::Field(_) | Proj::Deref | Proj::Variant(_) => {}
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ConstDef, ConstVal, Effect, EnumDef, GhostKind, HeapOp, IntTy, Intrinsic, LocalDecl, LocalOrigin, QName, Stmt, StructDef,
    };
    use makoto_base::FileId;

    fn stmt(kind: StmtKind) -> Stmt {
        Stmt { kind, site: Site(0), span: Span::DUMMY }
    }

    fn function(name: &str, args: &[(ParamMode, Ty)], action: StmtKind) -> Func {
        let mut params = vec![];
        let mut locals = vec![];
        for (i, (mode, ty)) in args.iter().enumerate() {
            params.push(Param { local: LocalId(i as u32), mode: *mode });
            locals.push(LocalDecl {
                origin: LocalOrigin::Source { name: format!("x{i}"), shadow: 0 },
                ty: ty.clone(),
                ghost: *mode == ParamMode::Ghost,
                mutable: false,
                span: Span::DUMMY,
            });
        }
        Func {
            name: QName::new("lib", name),
            public: true,
            test: false,
            inline_always: false,
            clear_registers: false,
            contract_cases: vec![],
            params,
            ret: Ty::Unit,
            locals,
            requires: vec![],
            ensures: vec![],
            trait_contract: None,
            decreases: vec![],
            effects: vec![],
            body: Some(vec![stmt(action), stmt(StmtKind::Return { value: None })]),
            intrinsic: None,
            partial: false,
            span: Span::DUMMY,
        }
    }

    // copy(&mut pair.left, &YES). The shifted version inserts a ghost parameter
    // and unrelated entries in each program table before the reachable graph.
    fn fixture(shifted: bool) -> Program {
        let n = u32::from(shifted);
        let mut args = vec![(ParamMode::RefMut, Ty::Struct(TypeId(n)))];
        if shifted {
            args.insert(0, (ParamMode::Ghost, Ty::MathNat));
        }
        let root = function(
            "root",
            &args,
            StmtKind::Call {
                dst: None,
                callee: Callee::Fn(FnId(n + 1)),
                args: vec![Arg::Mut(Place { local: LocalId(n), proj: vec![Proj::Field(0)] }), Arg::Const(n)],
                ghost_args: vec![],
            },
        );
        let helper = function(
            "copy",
            &[(ParamMode::RefMut, Ty::Bool), (ParamMode::Ref, Ty::Bool)],
            StmtKind::Assign { place: Place::local(LocalId(0)), src: Operand::Copy(LocalId(1)) },
        );
        let pair = TypeDef::Struct(StructDef {
            name: QName::new("lib", "Pair"),
            fields: vec![
                FieldDef { name: "left".into(), ty: Ty::Bool },
                FieldDef { name: "right".into(), ty: Ty::Bool },
                FieldDef { name: "tag".into(), ty: Ty::Enum(TypeId(n + 1)) },
            ],
            copy: true,
            linear: false,
            origin: None,
            span: Span::DUMMY,
        });
        let tag = TypeDef::Enum(EnumDef {
            name: QName::new("lib", "Tag"),
            variants: vec!["A".into()],
            payloads: vec![vec![Ty::Int(IntTy::U8)]],
            origin: None,
            span: Span::DUMMY,
        });
        let yes = ConstDef {
            name: QName::new("lib", "YES"),
            ty: Ty::Bool,
            value: Spec::new(SpecKind::Bool(true), Ty::Bool, Span::DUMMY),
            public: false,
            span: Span::DUMMY,
        };
        let mut p = Program {
            package: "lib".into(),
            files: vec![],
            types: vec![pair, tag],
            consts: vec![yes],
            spec_fns: vec![],
            lemmas: vec![],
            fns: vec![root, helper],
            examples: vec![],
            entry: None,
        };
        if shifted {
            let mut other = p.fns[1].clone();
            other.effects.push(Effect::Io);
            p.fns.insert(0, other);
            p.types.insert(0, p.types[1].clone());
            p.consts.insert(0, p.consts[0].clone());
        }
        p
    }

    #[test]
    fn linked_numbering_and_proof_edits_leave_identical_bytes() {
        let base = fixture(false);
        let mut p = fixture(true);
        let f = &mut p.fns[1];
        f.contract_cases.push(format!("model:sha256:{}", "0".repeat(64)));
        let body = f.body.as_mut().unwrap();
        body[0].span = Span::new(FileId(3), 7, 18);
        body[0].site = Site(1);
        body.insert(0, stmt(StmtKind::Ghost(GhostKind::Assume { prop: p.consts[1].value.clone() })));
        p.fns[2].name = QName::new("other", "renamed");
        p.consts[1].value.span = Span::new(FileId(4), 40, 44);
        let bytes = contract_model_bytes(&base, FnId(0)).unwrap();
        assert_eq!(contract_model_bytes(&p, FnId(1)).unwrap(), bytes);
        let model = makoto_base::from_canonical(std::str::from_utf8(&bytes).unwrap()).unwrap();
        assert_eq!(model["fns"].as_array().unwrap().len(), 2);
        assert_eq!(model["types"].as_array().unwrap().len(), 2);
        assert_eq!(model["consts"].as_array().unwrap().len(), 1);
        assert_eq!(contract_model_digest(&p, FnId(1)).unwrap(), digest(DigestKind::Core, &bytes).to_hex());
    }

    #[test]
    fn binds_helper_computation_loan_destination_constant_and_reachable_layout() {
        let base = fixture(false);
        let hash = contract_model_digest(&base, FnId(0)).unwrap();
        let changed = |p: Program| assert_ne!(contract_model_digest(&p, FnId(0)).unwrap(), hash);
        let mut p = base.clone();
        let StmtKind::Assign { src, .. } = &mut p.fns[1].body.as_mut().unwrap()[0].kind else { panic!() };
        *src = Operand::Const(ConstVal::Bool(false));
        changed(p);
        let mut p = base.clone();
        let StmtKind::Call { args, .. } = &mut p.fns[0].body.as_mut().unwrap()[0].kind else { panic!() };
        args[0] = Arg::Mut(Place { local: LocalId(0), proj: vec![Proj::Field(1)] });
        changed(p);
        let mut p = base.clone();
        p.fns[1].params[1].mode = ParamMode::Value;
        changed(p);
        let mut p = base.clone();
        p.consts[0].value.kind = SpecKind::Bool(false);
        changed(p);
        let mut p = base.clone();
        let TypeDef::Struct(s) = &mut p.types[0] else { panic!() };
        s.fields.swap(0, 1);
        changed(p);
        let mut p = base;
        let TypeDef::Enum(e) = &mut p.types[1] else { panic!() };
        e.payloads[0][0] = Ty::Int(IntTy::U16);
        changed(p);
    }

    #[test]
    fn vector_identity_binds_intrinsics_without_changing_the_pure_boundary() {
        let mut p = fixture(false);
        let id = FnId(0);
        let plain = contract_model_digest(&p, id).unwrap();
        assert_ne!(vector_model_digest(&p, id).unwrap(), plain);
        p.fns[1].effects.push(Effect::Alloc);
        p.fns[1].body = None;
        p.fns[1].intrinsic = Some(Intrinsic::Heap(HeapOp::VecTryReserve));
        let reserve = vector_model_digest(&p, id).unwrap();
        assert!(contract_model_digest(&p, id).is_none());
        p.fns[1].effects.clear();
        p.fns[1].intrinsic = Some(Intrinsic::Heap(HeapOp::VecPush));
        assert_ne!(reserve, vector_model_digest(&p, id).unwrap());
        assert!(contract_model_digest(&p, id).is_none());
        for op in [Intrinsic::Heap(HeapOp::VecEnvCopy), Intrinsic::ReadByte] {
            p.fns[1].intrinsic = Some(op);
            assert!(vector_model_digest(&p, id).is_none());
        }
    }

    #[test]
    fn rejects_incomplete_or_impure_dependencies() {
        let mut p = fixture(false);
        let call = p.fns[0].body.as_mut().unwrap()[0].clone();
        p.fns[0].body.as_mut().unwrap()[0] = stmt(StmtKind::If {
            cond: Operand::Const(ConstVal::Bool(false)),
            then_block: vec![call],
            else_block: vec![],
        });
        assert!(contract_model_digest(&p, FnId(0)).is_some());
        let denied = |edit: fn(&mut Program)| {
            let mut copy = p.clone();
            edit(&mut copy);
            assert!(contract_model_digest(&copy, FnId(0)).is_none());
            assert!(vector_model_digest(&copy, FnId(0)).is_none());
        };
        denied(|p| p.fns[1].effects.push(Effect::Io));
        denied(|p| p.fns[1].body = None);
        denied(|p| p.fns.truncate(1));
        denied(|p| p.types.truncate(1));
        denied(|p| p.consts.clear());
        denied(|p| p.consts[0].value.kind = SpecKind::SelfValue);
        denied(|p| p.fns[0].locals[0].ghost = true);
    }
}
