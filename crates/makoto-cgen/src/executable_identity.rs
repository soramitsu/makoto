//! Canonical identity of a closed scalar/array/byte-slice call graph after ghost erasure.
use makoto_base::{Digest, Span};
use makoto_core::*;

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
                unroll,
                body,
                ..
            } => {
                *unroll = false;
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

pub(crate) fn executable_identity(program: &Program, entry: FnId) -> Option<(usize, Digest)> {
    let graph = executable_graph(program, entry)?;
    Some((graph.fns.len(), graph.digest().ok()?))
}

pub(crate) fn executable_graph(program: &Program, entry: FnId) -> Option<Program> {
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
        // D-212: a function that clears registers keeps its own code, never a substitute.
        if !f.effects.is_empty() || f.intrinsic.is_some() || f.clear_registers {
            return None;
        }
        f.span = Span::DUMMY;
        f.public = false;
        f.test = false;
        f.inline_always = false;
        f.contract_cases.clear();
        f.name = QName::new("", "");
        f.requires.clear();
        f.ensures.clear();
        f.decreases.clear();
        for local in &mut f.locals {
            // Named types would require their definitions in this closed graph.
            if !matches!(local.ty, Ty::Int(_) | Ty::Bool)
                && !matches!(&local.ty, Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
                && !matches!(&local.ty, Ty::Array(t, _) if matches!(**t, Ty::Int(_)))
            {
                return None;
            }
            local.span = Span::DUMMY;
            local.origin = LocalOrigin::Temp(0);
        }
        normalize_block(f.body.as_mut()?, &mut ids)?;
        graph.fns.push(f);
    }
    Some(graph)
}
