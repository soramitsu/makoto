//! Structural eligibility for reduction of a closed test. Both the goal generator
//! and the interpreter inspect the same validated Core, before reducing any code.

use crate::{Arg, Callee, FnId, GhostKind, Program, StmtKind, Ty};
use std::collections::BTreeSet;

/// The executable assertion sites of a closed test in Core order, including
/// assertions in untaken branches and loop bodies. `None` leaves the entire
/// test to modular verification. Eligibility alone says nothing about truth,
/// termination or the number of times any site is reached.
///
/// The test has no inputs or ghost state. Its callees may have erasable proofs
/// of their own, which keep all their ordinary obligations. Walk every branch
/// of the transitive call graph, including apparently unreachable calls. Some
/// host operations have an empty effect set, so reject intrinsics explicitly.
pub fn closed_test_assertions(p: &Program, root: FnId) -> Option<Vec<u32>> {
    let test = p.fns.get(root.index())?;
    if !test.test || !test.params.is_empty() || test.ret != Ty::Unit || !test.requires.is_empty() || test.locals.iter().any(|l| l.ghost) {
        return None;
    }

    scan(p, root, true).map(|(sites, _)| sites)
}

/// Whether a finite boundary equation can be checked without a host,
/// mutable external state, a test body or any allocation oracle.
pub fn pure_call_closure(p: &Program, root: FnId) -> bool {
    scan(p, root, false).is_some()
}

/// All executable dependencies, including the root. A refinement predicate
/// may not inspect a function that the paired execution treats as opaque.
pub(crate) fn pure_functions(p: &Program, root: FnId) -> Option<BTreeSet<FnId>> {
    scan(p, root, false).map(|(_, functions)| functions)
}

fn scan(p: &Program, root: FnId, test: bool) -> Option<(Vec<u32>, BTreeSet<FnId>)> {
    let mut sites = Vec::new();
    let mut functions = vec![root];
    let mut seen = BTreeSet::from([root]);
    while let Some(id) = functions.pop() {
        let f = p.fns.get(id.index())?;
        if (!test && f.test) || f.partial || !f.effects.is_empty() || f.intrinsic.is_some() {
            return None;
        }
        let mut blocks = vec![f.body.as_ref()?];
        while let Some(block) = blocks.pop() {
            for stmt in block {
                match &stmt.kind {
                    StmtKind::Call { callee: Callee::Fn(target), args, .. } => {
                        if (test && *target == root) || args.iter().any(|a| matches!(a, Arg::Scratch(_))) {
                            return None;
                        }
                        if seen.insert(*target) {
                            functions.push(*target);
                        }
                    }
                    StmtKind::If { then_block, else_block, .. } => blocks.extend([then_block, else_block]),
                    StmtKind::Switch { arms, .. } => blocks.extend(arms.iter().map(|arm| &arm.body)),
                    StmtKind::While { head, body, .. } => blocks.extend([head, body]),
                    StmtKind::Ghost(kind) if test && id == root => match kind {
                        GhostKind::Assert { .. } => sites.push(stmt.site.0),
                        _ => return None,
                    },
                    StmtKind::Spawn { .. } | StmtKind::WithLock { .. } => return None,
                    StmtKind::Ghost(_)
                    | StmtKind::Let { .. }
                    | StmtKind::BoundsCheck { .. }
                    | StmtKind::Assign { .. }
                    | StmtKind::Return { .. }
                    | StmtKind::Unreachable
                    | StmtKind::Break { .. }
                    | StmtKind::Continue { .. }
                    | StmtKind::VariantCheck { .. }
                    | StmtKind::RangeCheck { .. }
                    | StmtKind::Drop { .. } => {}
                }
            }
        }
    }
    sites.sort_unstable();
    Some((sites, seen))
}
