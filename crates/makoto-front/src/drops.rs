//! Static drop elaboration (03 §6.2). Run on whole bodies after move checking,
//! so explicit returns, generated early returns and all loop edges are handled
//! uniformly. The validator independently checks the resulting Core.
use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Ownership {
    Plain,
    Affine,
    Linear,
}

use Ownership::*;

/// Wrappers can raise the minimum ownership to Affine. Keep walking to
/// detect an inner linear value, even inside an owning container.
fn ownership(mut ty: &Ty, classes: &[Ownership]) -> Ownership {
    let mut minimum = Plain;
    loop {
        match ty {
            Ty::Task(_) => return Linear,
            Ty::Box(x) | Ty::Vec(x) | Ty::Mutex(x) | Ty::Shared(x) | Ty::Atomic(x) => {
                minimum = Affine;
                ty = x;
            }
            Ty::Option(x) | Ty::Array(x, _) => ty = x,
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => return minimum.max(classes[id.index()]),
            _ => return minimum,
        }
    }
}

/// Ownership propagates through fields and payloads. Compute the least fixed
/// point once: following a nominal type through Box or Vec can form a cycle.
fn classify(types: &[TypeDef]) -> Vec<Ownership> {
    let mut classes = vec![Plain; types.len()];
    loop {
        let mut changed = false;
        for (k, t) in types.iter().enumerate() {
            let class = match t {
                TypeDef::Struct(s) if s.linear => Linear,
                TypeDef::Struct(s) => s.fields.iter().map(|f| ownership(&f.ty, &classes)).max().unwrap_or(Plain),
                TypeDef::Enum(e) => e.payloads.iter().flatten().map(|t| ownership(t, &classes)).max().unwrap_or(Plain),
                TypeDef::Refine(r) => ownership(&r.base, &classes),
            };
            if class != classes[k] {
                classes[k] = class;
                changed = true;
            }
        }
        if !changed {
            return classes;
        }
    }
}

fn check_elements(t: &Ty, span: Span, classes: &[Ownership], d: &mut Diagnostics) {
    match t {
        Ty::Vec(x) | Ty::Shared(x) if ownership(x, classes) == Linear => {
            d.push(Diagnostic::error(codes::LINEAR_ELEMENT, span, "Vec and Shared cannot contain a linear value"));
        }
        Ty::Option(x) | Ty::Array(x, _) | Ty::Slice(x) | Ty::Vec(x) | Ty::Box(x) | Ty::Shared(x) | Ty::Task(x) | Ty::Mutex(x) | Ty::Atomic(x) => {
            check_elements(x, span, classes, d)
        }
        _ => {}
    }
}

pub(crate) fn elaborate(program: &mut Program, env: &crate::env::Env) -> Result<(), Diagnostics> {
    let types = &program.types;
    let classes = classify(types);
    // Source enum moves require ownership even when every payload is Copy.
    // Core has no enum derive flag. After Shimenawa has checked each move,
    // emit the structural Copy spelling for these resource-free values only.
    // This leaves derived, fieldless, owning and linear enums unchanged.
    let mut copy_enums = BTreeSet::new();
    for (k, t) in types.iter().enumerate() {
        let id = TypeId(k as u32);
        if classes[k] == Plain && matches!(t, TypeDef::Enum(e) if e.has_payloads())
            && !env.enum_is_copy(id) && makoto_validate::validate::is_copy(program, &Ty::Enum(id))
        {
            copy_enums.insert(id);
        }
    }
    let mut errors = Diagnostics::new();
    for t in types {
        match t {
            TypeDef::Struct(s) => s.fields.iter().for_each(|f| check_elements(&f.ty, s.span, &classes, &mut errors)),
            TypeDef::Enum(e) => e.payloads.iter().flatten().for_each(|t| check_elements(t, e.span, &classes, &mut errors)),
            TypeDef::Refine(r) => check_elements(&r.base, r.span, &classes, &mut errors),
        }
    }
    for f in &mut program.fns {
        let Some(body) = &mut f.body else {
            if matches!(
                f.intrinsic,
                Some(Intrinsic::Heap(HeapOp::BoxTryNew | HeapOp::SharedTryNew) | Intrinsic::Sync(SyncOp::TaskDetach))
            ) {
                if let Some(param) = f.locals.first() {
                    let ty = match (f.intrinsic, &param.ty) {
                        (Some(Intrinsic::Sync(SyncOp::TaskDetach)), Ty::Task(x)) => &**x,
                        _ => &param.ty,
                    };
                    if ownership(ty, &classes) == Linear {
                        errors.push(Diagnostic::error(
                            codes::LINEAR_ELEMENT,
                            f.span,
                            format!("{} may discard a linear value", f.name),
                        ));
                    }
                }
            }
            continue;
        };
        check_elements(&f.ret, f.span, &classes, &mut errors);
        let mut owned = BTreeSet::new();
        let mut live = BTreeSet::new();
        for (k, l) in f.locals.iter().enumerate() {
            check_elements(&l.ty, l.span, &classes, &mut errors);
            if l.ghost || ownership(&l.ty, &classes) == Plain {
                continue;
            }
            let id = LocalId(k as u32);
            if let Some(p) = f.params.get(k) {
                if p.mode != ParamMode::Value {
                    continue;
                }
                live.insert(id);
            }
            owned.insert(id);
        }
        let mut pass = Pass {
            types,
            classes: &classes,
            copy_enums: &copy_enums,
            locals: &f.locals,
            owned,
            loops: Vec::new(),
            errors: &mut errors,
        };
        pass.block(body, live);
        crate::body::number_sites(body);
    }
    if errors.has_errors() {
        Err(errors)
    } else {
        Ok(())
    }
}

type Live = BTreeSet<LocalId>;

struct Pass<'a> {
    types: &'a [TypeDef],
    classes: &'a [Ownership],
    copy_enums: &'a BTreeSet<TypeId>,
    locals: &'a [LocalDecl],
    owned: Live,
    loops: Vec<Live>,
    errors: &'a mut Diagnostics,
}

fn read_rvalue(rv: &mut Rvalue, mut consume: impl FnMut(&mut Operand)) {
    match rv {
        Rvalue::Use(x)
        | Rvalue::Coerce(x)
        | Rvalue::Some(x)
        | Rvalue::Unbox(x)
        | Rvalue::Unpack(x)
        | Rvalue::Cast { arg: x, .. }
        | Rvalue::Unary { arg: x, .. }
        | Rvalue::Repeat { elem: x, .. } => consume(x),
        Rvalue::Binary { lhs, rhs, .. } => {
            consume(lhs);
            consume(rhs);
        }
        Rvalue::Struct { fields, .. } | Rvalue::Variant { fields, .. } | Rvalue::Array(fields) => {
            for x in fields {
                consume(x);
            }
        }
        Rvalue::Len(_) | Rvalue::Load(_) | Rvalue::Tag(_) | Rvalue::None => {}
    }
}

impl Pass<'_> {
    fn consume(&self, o: &mut Operand, live: &mut Live) {
        let Operand::Move(l) = *o else { return };
        live.remove(&l);
        let mut ty = &self.locals[l.index()].ty;
        while let Ty::Option(t) | Ty::Array(t, _) = ty {
            ty = t;
        }
        if matches!(ty, Ty::Enum(id) if self.copy_enums.contains(id)) {
            *o = Operand::Copy(l);
        }
    }

    fn init(&self, id: LocalId, live: &mut Live) {
        if self.owned.contains(&id) {
            live.insert(id);
        }
    }

    fn release(&mut self, out: &mut Block, place: Place, class: Ownership, span: Span) {
        match class {
            Plain => {}
            Affine => out.push(Stmt {
                span,
                site: Site(0),
                kind: StmtKind::Drop { place },
            }),
            Linear => {
                let decl = &self.locals[place.local.index()];
                self.errors.push(
                    Diagnostic::error(codes::LINEAR_NOT_CONSUMED, span, "a linear value must be consumed on this path")
                        .with_label(decl.span, "the value is owned here"),
                );
            }
        }
    }

    /// On each path, release newly dead values in reverse declaration order.
    fn trim(&mut self, out: &mut Block, live: &Live, keep: &Live, span: Span) {
        for &id in live.iter().rev().filter(|id| !keep.contains(id)) {
            self.release(out, Place::local(id), ownership(&self.locals[id.index()].ty, self.classes), span);
        }
    }

    fn loop_edge(&mut self, out: &mut Block, live: &Live, depth: u32, span: Span) {
        let k = self.loops.len() - 1 - depth as usize;
        let keep = self.loops[k].clone();
        if !keep.is_subset(live) {
            self.errors.push(Diagnostic::error(
                codes::USE_AFTER_MOVE,
                span,
                "an outer owner moved in a loop must be restored before this edge",
            ));
        }
        self.trim(out, live, &keep, span);
    }

    /// Returning or jumping arms have already handled their own exits.
    fn balance(&mut self, arms: Vec<(&mut Block, Option<Live>)>, span: Span) -> Option<Live> {
        let mut it = arms.iter().filter_map(|(_, end)| end.as_ref());
        let mut keep = it.next()?.clone();
        for end in it {
            keep.retain(|x| end.contains(x));
        }
        for (body, end) in arms {
            if let Some(end) = end {
                self.trim(body, &end, &keep, span);
            }
        }
        Some(keep)
    }

    fn check_pattern(&mut self, scrutinee: &Operand, pat: &Pattern, span: Span) {
        let Operand::Move(l) = scrutinee else { return };
        let ty = &self.locals[l.index()].ty;
        if ownership(ty, self.classes) != Linear {
            return;
        }
        let dropped = match pat {
            Pattern::Wildcard => true,
            Pattern::Bind { variant, binds } => {
                let payload: &[Ty] = match ty {
                    Ty::Enum(e) => match &self.types[e.index()] {
                        TypeDef::Enum(t) => t.payloads.get(*variant as usize).map(Vec::as_slice).unwrap_or(&[]),
                        _ => &[],
                    },
                    Ty::Option(x) => std::slice::from_ref(&**x),
                    _ => &[],
                };
                payload.iter().zip(binds).any(|(t, b)| b.is_none() && ownership(t, self.classes) == Linear)
            }
            _ => false,
        };
        if dropped {
            self.errors
                .push(Diagnostic::error(codes::LINEAR_NOT_CONSUMED, span, "a linear payload needs a binding"));
        }
    }

    fn block(&mut self, body: &mut Block, mut live: Live) -> Option<Live> {
        let mut original = std::mem::take(body).into_iter();
        while let Some(mut s) = original.next() {
            let span = s.span;
            let mut end = false;
            match &mut s.kind {
                StmtKind::Let { dst, rv } => {
                    read_rvalue(rv, |o| self.consume(o, &mut live));
                    self.init(*dst, &mut live);
                }
                StmtKind::Assign { place, src } => {
                    // The RHS is materialised already. For x = x, the move
                    // uninitialises the destination before its old-value check.
                    self.consume(src, &mut live);
                    if !place.proj.is_empty() || !self.owned.contains(&place.local) || live.contains(&place.local) {
                        if let Operand::Move(id) = src {
                            let class = ownership(&self.locals[id.index()].ty, self.classes);
                            self.release(body, place.clone(), class, span);
                        }
                    }
                    if place.proj.is_empty() {
                        self.init(place.local, &mut live);
                    }
                }
                StmtKind::Call { dst, args, .. } | StmtKind::WithLock { dst, args, .. } => {
                    for a in args {
                        if let Arg::Value(o) = a {
                            self.consume(o, &mut live);
                        }
                    }
                    if let Some(id) = dst {
                        self.init(*id, &mut live);
                    }
                }
                StmtKind::Spawn { dst, args, .. } => {
                    for a in args {
                        self.consume(a, &mut live);
                    }
                    self.init(*dst, &mut live);
                }
                StmtKind::If { then_block, else_block, .. } => {
                    let left = self.block(then_block, live.clone());
                    let right = self.block(else_block, live.clone());
                    match self.balance(vec![(then_block, left), (else_block, right)], span) {
                        Some(next) => live = next,
                        None => end = true,
                    }
                }
                StmtKind::Switch { scrutinee, arms } => {
                    let moved_option = matches!(scrutinee, Operand::Move(l) if matches!(self.locals[l.index()].ty, Ty::Option(_)));
                    self.consume(scrutinee, &mut live);
                    let mut paths = Vec::new();
                    for arm in arms {
                        let mut own = live.clone();
                        // Core matches a copied Option payload with Some, not Bind.
                        if moved_option && matches!(scrutinee, Operand::Copy(_)) {
                            if let Pattern::Bind { variant: 1, binds } = &arm.pattern {
                                if let [binder] = binds.as_slice() {
                                    arm.pattern = Pattern::Some(*binder);
                                }
                            }
                        }
                        self.check_pattern(scrutinee, &arm.pattern, span);
                        if let Pattern::Bind { binds, .. } = &arm.pattern {
                            for id in binds.iter().flatten() {
                                self.init(*id, &mut own);
                            }
                        }
                        let exit = self.block(&mut arm.body, own);
                        paths.push((&mut arm.body, exit));
                    }
                    match self.balance(paths, span) {
                        Some(next) => live = next,
                        None => end = true,
                    }
                }
                StmtKind::While { head, body: inner, .. } => {
                    self.loops.push(live.clone());
                    if let Some(head_end) = self.block(head, live.clone()) {
                        if head_end != live {
                            self.errors
                                .push(Diagnostic::error(codes::USE_AFTER_MOVE, span, "a loop condition must preserve its live owners"));
                        }
                        if let Some(back) = self.block(inner, head_end) {
                            self.loop_edge(inner, &back, 0, span);
                        }
                    } else {
                        end = true;
                    }
                    self.loops.pop();
                }
                StmtKind::Break { depth } | StmtKind::Continue { depth } => {
                    self.loop_edge(body, &live, *depth, span);
                    end = true;
                }
                StmtKind::Return { value } => {
                    if let Some(o) = value {
                        self.consume(o, &mut live);
                    }
                    self.trim(body, &live, &Live::new(), span);
                    end = true;
                }
                StmtKind::Unreachable => end = true,
                StmtKind::Drop { place } => {
                    if place.proj.is_empty() {
                        if live.remove(&place.local) {
                            self.release(body, place.clone(), ownership(&self.locals[place.local.index()].ty, self.classes), span);
                        }
                        continue;
                    }
                }
                StmtKind::BoundsCheck { .. } | StmtKind::RangeCheck { .. } | StmtKind::VariantCheck { .. } | StmtKind::Ghost(_) => {}
            }
            body.push(s);
            if end {
                body.extend(original);
                return None;
            }
        }
        Some(live)
    }
}
