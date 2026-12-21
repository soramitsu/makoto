//! Fold guarded copies of a loop step back into the original while loop.
//!
//! Write G for the guard and B for the step. The equation
//!   while G { B } = if G { B; while G { B } }
//! holds at every loop head, including early returns and faults. Therefore
//! a guarded copy immediately before a loop peels one step. Guarded copies
//! at the end of B group consecutive steps into one outer iteration. When
//! an inner test is false, the additional tests are pure and observe the
//! same unchanged state. There is no limit on the dynamic iteration count.
//!
//! Establish these premises independently in each checked closure, then
//! compare the two residual programs with the control-region checker.

use super::{control, model, scalar, ControlModel, Ids, Slots};
use crate::{Block, ConstVal, FnId, LocalId, Operand, Program, Rvalue, Site, Stmt, StmtKind, Ty};
use makoto_base::Span;
use serde::Serialize;
use std::collections::BTreeSet;

pub struct LoopModel {
    pub control: ControlModel,
    /// Count all loop sites, including steps that needed no normalization.
    pub loop_count: usize,
    pub rewrites: Vec<LoopRewrite>,
}

/// Site information for replay. Ordinals are local to the rooted closure.
#[derive(Serialize)]
pub struct LoopRewrite {
    pub function: usize,
    pub loop_index: usize,
    pub unrolls: usize,
    pub peels: usize,
    pub head_statements: usize,
    pub body_statements: usize,
}

pub fn loop_model(p: &Program, root: FnId) -> Option<LoopModel> {
    let mut m = model(p, root, "makoto.loop-skeleton.v1")?;
    let mut ids = Ids::preserving(&m)?;
    let mut rewrites = vec![];
    let mut loop_count = 0;
    // Bound the cost of constructing and checking candidate renamings.
    let mut budget = 4_000_000usize;
    for (function, f) in m.fns.iter_mut().enumerate() {
        let mut trace = Slots(
            (0..u32::try_from(f.locals.len()).ok()?)
                .map(|i| Some(LocalId(i)))
                .collect(),
            Some(Default::default()),
        );
        ids.block(&mut trace, &mut f.body)?;
        let mut total = vec![0; f.locals.len()];
        for id in trace.1.as_mut()?.drain(..) {
            total[id.index()] += 1;
        }
        for p in &f.params {
            total[p.local.index()] += 1;
        }
        let mut pass = Pass {
            ids: &mut ids,
            trace,
            total,
            locals: &f.locals,
            function,
            next: 0,
            budget: &mut budget,
            rewrites: &mut rewrites,
        };
        pass.block(&mut f.body);
        loop_count += pass.next;
        if budget == 0 {
            return None;
        }
    }
    // Factoring removes unreferenced slots left behind by the deleted
    // copies and checks that all surviving slot references still resolve.
    Some(LoopModel {
        control: control::factor(m)?,
        loop_count,
        rewrites,
    })
}

struct Pass<'a> {
    ids: &'a mut Ids,
    trace: Slots,
    total: Vec<usize>,
    locals: &'a [Ty],
    function: usize,
    next: usize,
    budget: &'a mut usize,
    rewrites: &'a mut Vec<LoopRewrite>,
}

#[derive(PartialEq)]
struct Piece {
    types: Vec<Ty>,
    code: Block,
}

impl Pass<'_> {
    fn block(&mut self, block: &mut Block) {
        for mut stmt in std::mem::take(block) {
            match &mut stmt.kind {
                StmtKind::While {
                    head, cond, body, ..
                } => {
                    let index = self.next;
                    self.next += 1;
                    if let Some((step, unrolls, peels)) = self.copies(block, head, cond, body) {
                        let prefix = peels * (head.len() + 1);
                        block.truncate(block.len() - prefix);
                        body.truncate(step);
                        self.rewrites.push(LoopRewrite {
                            function: self.function,
                            loop_index: index,
                            unrolls,
                            peels,
                            head_statements: head.len(),
                            body_statements: step,
                        });
                    }
                    self.block(head);
                    self.block(body);
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.block(then_block);
                    self.block(else_block);
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        self.block(&mut arm.body);
                    }
                }
                _ => {}
            }
            block.push(stmt);
        }
    }

    fn copies(
        &mut self,
        before: &[Stmt],
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
    ) -> Option<(usize, usize, usize)> {
        let width = head.len() + 1;
        if body.is_empty() || !safe_test(head, cond, self.locals) {
            return None;
        }
        let tail = guarded(body.last()?).map(|(_, b)| b.len());
        if tail.is_none() && before.last().and_then(guarded).is_none() {
            return None;
        }
        let test = self.piece(head, Some(cond))?;
        let mut step = body.len();
        let mut unrolls = 0;
        // Also accept a run of independently guarded copies, all of
        // which must be checked. A partial or changed suffix stays put.
        if let Some(n) = tail.filter(|&n| n > 0 && n < body.len()) {
            let rest = &body[n..];
            if rest.len().is_multiple_of(width) {
                let expected = self.piece(&body[..n], None)?;
                if rest
                    .chunks_exact(width)
                    .all(|chunk| self.matches(chunk, &test, &expected))
                {
                    step = n;
                    unrolls = rest.len() / width;
                }
            }
        }
        let mut peels = 0;
        if before.last().and_then(guarded).is_some() {
            let expected = self.piece(&body[..step], None)?;
            for chunk in before.rchunks_exact(width) {
                if !self.matches(chunk, &test, &expected) {
                    break;
                }
                peels += 1;
            }
        }
        (unrolls + peels > 0).then_some((step, unrolls, peels))
    }

    fn matches(&mut self, chunk: &[Stmt], test: &Piece, step: &Piece) -> bool {
        let Some((last, head)) = chunk.split_last() else {
            return false;
        };
        let Some((cond, body)) = guarded(last) else {
            return false;
        };
        body.len() == step.code.len()
            && self.piece(head, Some(cond)).as_ref() == Some(test)
            && self.piece(body, None).as_ref() == Some(step)
    }

    // Compare full typed Core, including loan destinations, effect order,
    // bounds checks and every return edge. Only slots private to the one
    // piece may be renamed. In particular, loop-carried state, parameter
    // IDs and locals shared by the two copies keep their original IDs.
    fn piece(&mut self, stmts: &[Stmt], cond: Option<&Operand>) -> Option<Piece> {
        *self.budget = self
            .budget
            .saturating_sub(self.locals.len() + stmts.len() + 1);
        if *self.budget == 0 {
            return None;
        }
        let mut code = stmts.to_vec();
        if let Some(cond) = cond {
            code.push(Stmt {
                kind: StmtKind::If {
                    cond: cond.clone(),
                    then_block: vec![],
                    else_block: vec![],
                },
                span: Span::DUMMY,
                site: Site(0),
            });
        }
        self.trace.1.as_mut()?.clear();
        self.ids.block(&mut self.trace, &mut code)?;
        let mut local = vec![0; self.locals.len()];
        for id in self.trace.1.as_ref()? {
            local[id.index()] += 1;
        }
        let mut rename = Slots(self.trace.0.clone(), None);
        let mut types = vec![];
        let base = self.locals.len();
        for id in self.trace.1.as_mut()?.drain(..) {
            let i = id.index();
            if local[i] == self.total[i] && rename.0[i] == Some(id) {
                rename.0[i] = Some(LocalId(u32::try_from(base + types.len()).ok()?));
                types.push(self.locals[i].clone());
            }
        }
        self.ids.block(&mut rename, &mut code)?;
        let mut fresh = BTreeSet::new();
        declarations(&code, base, &mut fresh)?;
        (fresh.len() == types.len()).then_some(Piece { types, code })
    }
}

fn guarded(stmt: &Stmt) -> Option<(&Operand, &Block)> {
    match &stmt.kind {
        StmtKind::If {
            cond,
            then_block,
            else_block,
        } if else_block.is_empty() => Some((cond, then_block)),
        _ => None,
    }
}

// No calls, initialization of externally visible slots, moves or writes
// through places. A successful false test is therefore repeatable.
fn safe_test(head: &[Stmt], cond: &Operand, locals: &[Ty]) -> bool {
    matches!(cond, Operand::Copy(_) | Operand::Const(ConstVal::Bool(_)))
        && head.iter().all(|stmt| match &stmt.kind {
            StmtKind::Let { dst, rv } if matches!(locals[dst.index()], Ty::Bool | Ty::Int(_)) => {
                scalar::inputs(rv, locals).is_some()
                    || matches!(rv, Rvalue::Len(p) if p.proj.is_empty())
            }
            _ => false,
        })
}

// Every initialization in a step must name a private slot and vice
// versa. Checked Core supplies definite initialization and explicit drops.
// Loops and jumps inside a copied step are outside this rule.
fn declarations(block: &Block, base: usize, fresh: &mut BTreeSet<LocalId>) -> Option<()> {
    let add = |id: LocalId, fresh: &mut BTreeSet<LocalId>| {
        fresh.insert(id);
        (id.index() >= base).then_some(())
    };
    for s in block {
        match &s.kind {
            StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } => add(*dst, fresh)?,
            StmtKind::Call { dst: Some(dst), .. } => add(*dst, fresh)?,
            StmtKind::RangeCheck { lo_dst, hi_dst, .. } => {
                add(*lo_dst, fresh)?;
                add(*hi_dst, fresh)?;
            }
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                declarations(then_block, base, fresh)?;
                declarations(else_block, base, fresh)?;
            }
            StmtKind::Assign { .. }
            | StmtKind::Call { dst: None, .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Return { .. } => {}
            _ => return None,
        }
    }
    Some(())
}
