//! Recognize scalar UTF-8 validation and its word-at-a-time implementation.
//!
//! Each identity is the canonical Core digest of a complete executable call graph. Function
//! names, declaration order, source locations and erased proof material do not
//! participate. Inputs cannot supply a digest. A changed constant, operation,
//! branch, bounds check or callee changes the compiler's computed identity.
use makoto_base::{Digest, Span};
use makoto_core::*;

// These fixed identities come from the reviewed scalar sequence decoder, the
// eight-byte SWAR walker with its lane and equality functions, and the scalar
// decoder that delegates long suffixes to that walker. They are independent
// of the user's source and its claims. Review algorithm changes before
// repinning. The tests exercise all three and mutate every level of the graph.
const SCALAR: &str = "sha256:df0c7642196cdd2cab27d6290cddab7f6edc2c5d8271a72338675cbe6bbfb5e9";
const WORDS: &str = "sha256:84aba9793be142cedc61a024a2d82566eb23e7e159306f3d58a35d0b7401dab0";
const HYBRID: &str = "sha256:f073ad77a562404b0dcc31f185b4491906e77fe0910551611e58457f274a0c15";

fn normalize_block(body: &mut Block, ids: &mut Vec<FnId>) -> Option<()> {
    body.retain(|s| !matches!(s.kind, StmtKind::Ghost(_)));
    for stmt in body {
        stmt.span = Span::DUMMY;
        stmt.site = Site(0);
        match &mut stmt.kind {
            StmtKind::Call {
                callee: Callee::Fn(id),
                ghost_args,
                ..
            } => {
                ghost_args.clear();
                let index = match ids.iter().position(|other| other == id) {
                    Some(index) => index,
                    None if ids.len() < 4 => {
                        ids.push(*id);
                        ids.len() - 1
                    }
                    None => return None,
                };
                *id = FnId(index as u32);
            }
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                normalize_block(then_block, ids)?;
                normalize_block(else_block, ids)?;
            }
            StmtKind::While {
                head,
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.clear();
                decreases.clear();
                normalize_block(head, ids)?;
                normalize_block(body, ids)?;
            }
            StmtKind::Switch { .. } => return None,
            _ => {}
        }
    }
    Some(())
}

fn executable_identity(program: &Program, entry: FnId) -> Option<(usize, Digest)> {
    let mut graph = Program {
        package: String::new(),
        files: vec![],
        types: vec![],
        consts: vec![],
        spec_fns: vec![],
        lemmas: vec![],
        fns: vec![],
        examples: vec![],
        entry: None,
    };
    let mut ids = vec![entry];
    while let Some(id) = ids.get(graph.fns.len()) {
        let mut f = program.func(*id).clone();
        if !f.effects.is_empty() || f.intrinsic.is_some() {
            return None;
        }
        f.span = Span::DUMMY;
        f.public = false;
        f.test = false;
        f.name = QName::new("", "");
        f.requires.clear();
        f.ensures.clear();
        f.decreases.clear();
        for local in &mut f.locals {
            // Named types would require their definitions in this closed graph.
            if !matches!(local.ty, Ty::Int(_) | Ty::Bool)
                && !matches!(&local.ty, Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
            {
                return None;
            }
            local.span = Span::DUMMY;
            local.origin = LocalOrigin::Temp(0);
        }
        normalize_block(f.body.as_mut()?, &mut ids)?;
        graph.fns.push(f);
    }
    Some((graph.fns.len(), graph.digest().ok()?))
}

pub(crate) fn recognize(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [data, at, end] = f.params.as_slice() else {
        return false;
    };
    let ty = |p: &Param| &f.locals[p.local.index()].ty;
    if f.ret != Ty::Bool
        || data.mode != ParamMode::Ref
        || !matches!(ty(data), Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
        || [at, end]
            .iter()
            .any(|p| p.mode != ParamMode::Value || *ty(p) != Ty::Int(IntTy::Usize))
    {
        return false;
    }

    // Reject other slice predicates cheaply. The scalar and hybrid functions
    // start with a range check. The word walker starts at its second parameter.
    let first = f
        .body
        .iter()
        .flatten()
        .find(|s| !matches!(s.kind, StmtKind::Ghost(_)));
    let Some(StmtKind::Let { rv, .. }) = first.map(|s| &s.kind) else {
        return false;
    };
    if !matches!(rv, Rvalue::Len(place) if *place == Place::local(data.local))
        && !matches!(rv, Rvalue::Use(Operand::Copy(local)) if *local == at.local)
    {
        return false;
    }
    let Some((functions, identity)) = executable_identity(program, id) else {
        return false;
    };
    let expected = match functions {
        1 => SCALAR,
        3 => WORDS,
        4 => HYBRID,
        _ => return false,
    };
    identity.to_string() == expected
}
