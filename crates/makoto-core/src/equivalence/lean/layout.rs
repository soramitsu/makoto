//! Compute a loop cut from executable Core slots. Scope is lexical: a local
//! introduced in the body can be carried by a child but not by its parent.
use super::values::{field, operand, product, tuple, ty};
use crate::{
    Arg, BinOp, Func, LocalId, Operand, ParamMode, Pattern, Program, Rvalue, Spec, SpecBinOp,
    SpecKind, Stmt, StmtKind, Ty,
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Jump {
    Return,
    Break(u32),
    Continue(u32),
}

impl Jump {
    pub(super) fn name(self) -> String {
        match self {
            Self::Return => "ret".into(),
            Self::Break(n) => format!("br{n}"),
            Self::Continue(n) => format!("cont{n}"),
        }
    }
}

pub(super) struct Layout {
    pub(super) index: usize,
    pub(super) captures: Vec<LocalId>,
    pub(super) carried: Vec<LocalId>,
    pub(super) jumps: BTreeSet<Jump>,
}

pub(super) fn var(id: LocalId) -> String {
    format!("v{}", id.0)
}

pub(super) fn pack(ids: &[LocalId], tick: bool) -> String {
    tuple(
        &tick
            .then(|| "tick".into())
            .into_iter()
            .chain(ids.iter().copied().map(var))
            .collect::<Vec<_>>(),
    )
}

pub(super) fn unpack(ids: &[LocalId], tick: bool, src: &str) -> Option<String> {
    let names: Vec<_> = tick
        .then(|| "tick".into())
        .into_iter()
        .chain(ids.iter().copied().map(var))
        .collect();
    let mut out = String::new();
    for (i, name) in names.iter().enumerate() {
        out.push_str(&format!("let {name} := {}; ", field(src, i, names.len())?));
    }
    Some(out)
}

pub(super) fn shape(p: &Program, f: &Func, ids: &[LocalId], clock: Option<&str>) -> Option<String> {
    let mut xs: Vec<_> = clock.map(str::to_owned).into_iter().collect();
    for id in ids {
        xs.push(ty(p, &f.locals.get(id.index())?.ty)?);
    }
    Some(product(&xs))
}

impl Layout {
    pub(super) fn read(f: &Func, stmt: &Stmt) -> Option<Self> {
        let StmtKind::While { head, body, .. } = &stmt.kind else {
            return None;
        };
        let mut referenced: BTreeSet<_> = crate::contract_model::executable_slots(f, stmt)?
            .into_iter()
            .collect();
        let mut fresh = BTreeSet::new();
        let mut writes = BTreeSet::new();
        let mut jumps = BTreeSet::new();
        let mut todo = vec![(0, head), (0, body)];
        while let Some((depth, block)) = todo.pop() {
            for stmt in block {
                match &stmt.kind {
                    StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } => {
                        fresh.insert(*dst);
                    }
                    StmtKind::Assign { place, .. } => {
                        writes.insert(place.local);
                    }
                    StmtKind::Call { args, dst, .. } => {
                        fresh.extend(dst.iter().copied());
                        for arg in args {
                            if let Arg::Mut(place) = arg {
                                writes.insert(place.local);
                            }
                        }
                    }
                    StmtKind::If {
                        then_block,
                        else_block,
                        ..
                    } => todo.extend([(depth, then_block), (depth, else_block)]),
                    StmtKind::While { head, body, .. } => {
                        todo.extend([(depth + 1, head), (depth + 1, body)])
                    }
                    StmtKind::Switch { arms, .. } => {
                        for arm in arms {
                            match &arm.pattern {
                                Pattern::Some(id) => fresh.extend(id.iter().copied()),
                                Pattern::Bind { binds, .. } => {
                                    fresh.extend(binds.iter().flatten().copied())
                                }
                                _ => {}
                            }
                            todo.push((depth, &arm.body));
                        }
                    }
                    StmtKind::Return { .. } => {
                        jumps.insert(Jump::Return);
                        referenced.extend(
                            f.params
                                .iter()
                                .filter(|p| p.mode == ParamMode::RefMut)
                                .map(|p| p.local),
                        );
                    }
                    StmtKind::Break { depth: n } if *n > depth => {
                        jumps.insert(Jump::Break(*n - depth));
                    }
                    StmtKind::Continue { depth: n } if *n > depth => {
                        jumps.insert(Jump::Continue(*n - depth));
                    }
                    StmtKind::Break { .. }
                    | StmtKind::Continue { .. }
                    | StmtKind::Ghost(_)
                    | StmtKind::Unreachable => {}
                    _ => return None,
                }
            }
        }
        let (carried, captures) = referenced
            .difference(&fresh)
            .copied()
            .partition(|id| writes.contains(id));
        Some(Self {
            index: 0,
            captures,
            carried,
            jumps,
        })
    }

    pub(super) fn state(&self) -> String {
        pack(&self.carried, true)
    }

    pub(super) fn bind(&self) -> Option<String> {
        Some(unpack(&self.captures, false, "c")? + &unpack(&self.carried, true, "s")?)
    }

    pub(super) fn finish(&self) -> String {
        let s = self.state();
        if self.jumps.is_empty() {
            format!("some (.inr {s})")
        } else {
            format!("some (.inr (.done {s}))")
        }
    }

    // A ranking function is only a *proposal*. The generated theorem must
    // prove it strictly decreases for every possible backedge, including
    // those following an arbitrary sequence of opaque replies.
    pub(super) fn induction(&self, f: &Func, stmt: &Stmt) -> Option<(String, String)> {
        let StmtKind::While {
            head, decreases, ..
        } = &stmt.kind
        else {
            return None;
        };
        let mut inv = "True".to_owned();
        let mut rank = "0".to_owned();
        for stmt in head.iter().rev() {
            let StmtKind::Let {
                rv: Rvalue::Binary { op, lhs, rhs },
                ..
            } = &stmt.kind
            else {
                continue;
            };
            if !matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Ne
            ) {
                continue;
            }
            let (id, bound, reverse) = match (lhs, rhs) {
                (Operand::Copy(x), b) if self.carried.contains(x) => (*x, b, false),
                (b, Operand::Copy(x)) if self.carried.contains(x) => (*x, b, true),
                _ => continue,
            };
            if matches!(bound,Operand::Copy(x) if !self.captures.contains(x) && !self.carried.contains(x))
            {
                continue;
            }
            let Ty::Int(int) = f.locals.get(id.index())?.ty else {
                continue;
            };
            if int.signed() {
                continue;
            }
            let x = var(id);
            let b = operand(bound)?;
            let down = if *op == BinOp::Ne {
                decreases.first().is_some_and(|d| matches!(strip(d),SpecKind::Local(v) if *v==id) ||
                    matches!(strip(d),SpecKind::Binary(SpecBinOp::Sub,a,_) if matches!(strip(a),SpecKind::Local(v) if *v==id)))
            } else {
                matches!(op, BinOp::Gt | BinOp::Ge) != reverse
            };
            if down {
                rank = format!("{x}.toNat");
                if *op == BinOp::Ne {
                    inv = format!("{b} ≤ {x}");
                }
            } else {
                rank = format!("(~~~{x}).toNat");
                if !matches!(op, BinOp::Le | BinOp::Ge) {
                    inv = format!("{x} ≤ {b}");
                }
            }
            break;
        }
        if rank == "0" {
            if let Some(e) = decreases.first().and_then(|s| self.measure(s)) {
                rank = format!("Int.toNat {e}");
                inv = format!("(0 : Int) ≤ {e}");
            }
        }
        Some((inv, rank))
    }

    fn measure(&self, s: &Spec) -> Option<String> {
        Some(match strip(s) {
            SpecKind::Local(id) if self.captures.contains(id) || self.carried.contains(id) => {
                let base = match &s.kind {
                    SpecKind::Lift(t) => &t.ty,
                    _ => &s.ty,
                };
                match base {
                    Ty::Int(t) if t.signed() => format!("({}.toInt)", var(*id)),
                    Ty::Int(_) => format!("(Int.ofNat {}.toNat)", var(*id)),
                    _ => return None,
                }
            }
            SpecKind::Int(x) => format!("({} : Int)", x.parse::<num_bigint::BigInt>().ok()?),
            SpecKind::Binary(op, a, b) => {
                let op = match op {
                    SpecBinOp::Add => "+",
                    SpecBinOp::Sub => "-",
                    SpecBinOp::Mul => "*",
                    _ => return None,
                };
                format!("({} {op} {})", self.measure(a)?, self.measure(b)?)
            }
            _ => return None,
        })
    }
}

fn strip(s: &Spec) -> &SpecKind {
    match &s.kind {
        SpecKind::Lift(t) | SpecKind::Coerce(t) => strip(t),
        other => other,
    }
}
