//! Expose independent work to the Metal compiler without changing the
//! operations, order within an iteration, or number of threads.
use super::*;
use makoto_core::Stmt;

struct Plan {
    index: LocalId,
    end: usize,
    temporaries: BTreeSet<LocalId>,
}

// Called only after fixed::trips has established the induction variable,
// literal trip count and single update. Every memory access must be at the
// current position, even reads. Equal array arguments therefore remain safe.
fn plan(f: &Func, head: &[Stmt], body: &[Stmt]) -> Option<Plan> {
    use StmtKind::*;
    let Let {
        dst: predicate,
        rv: Rvalue::Binary {
            lhs: Operand::Copy(index),
            ..
        },
    } = &head[0].kind
    else {
        return None;
    };
    let Ty::Int(ty) = f.locals[index.index()].ty else {
        return None;
    };
    let one = Operand::Const(ConstVal::int(1, ty));
    let work = crate::parallel_loops::before_increment(body, *index, &one)?;
    // Ban reads of any value defined by the head or update and require
    // a dominating same-iteration definition of every written scalar.
    let mut written = BTreeSet::from([*predicate]);
    for s in body {
        match &s.kind {
            Let { dst, .. } | BoundsCheck { dst, .. } => {
                if dst == index || !written.insert(*dst) {
                    return None;
                }
            }
            Assign { place: p, .. } if !p.proj.is_empty() || p.local == *index => {}
            Ghost(_) => {}
            _ => return None,
        }
    }
    let mut temps = BTreeSet::new();
    let mut indices = BTreeSet::new();
    let mut store = false;
    let mut arithmetic = false;
    for s in work {
        let readable = |id: &LocalId| {
            !matches!(f.locals[id.index()].ty, Ty::Array(..))
                && (!written.contains(id) || temps.contains(id))
        };
        let input = |x: &Operand| match x {
            Operand::Copy(id) => readable(id),
            Operand::Const(_) => true,
            _ => false,
        };
        let indexed =
            |p: &Place| matches!(p.proj.as_slice(), [Proj::Index(i)] if indices.contains(i));
        match &s.kind {
            BoundsCheck {
                dst,
                index: Operand::Copy(i),
                place,
            } if i == index && place.proj.is_empty() => {
                indices.insert(*dst);
                temps.insert(*dst);
            }
            Let { dst, rv } => {
                let ok = match rv {
                    Rvalue::Load(p) if p.proj.is_empty() => readable(&p.local),
                    Rvalue::Load(p) => indexed(p),
                    Rvalue::Use(x) | Rvalue::Unary { arg: x, .. } | Rvalue::Cast { arg: x, .. } => {
                        input(x)
                    }
                    Rvalue::Binary { lhs, rhs, .. } => {
                        arithmetic = true;
                        input(lhs) && input(rhs)
                    }
                    _ => false,
                };
                if !ok {
                    return None;
                }
                temps.insert(*dst);
            }
            Assign { place, src } if indexed(place) && input(src) => store = true,
            Ghost(_) => {}
            _ => return None,
        }
    }
    temps.insert(*index);
    (arithmetic && store).then_some(Plan {
        index: *index,
        end: work.len(),
        temporaries: temps,
    })
}

impl Function<'_> {
    pub(super) fn schedule(
        &mut self,
        head: &[Stmt],
        body: &[Stmt],
        n: usize,
    ) -> Result<bool, String> {
        let width = self.interleave;
        if n % width != 0 {
            return Ok(false);
        }
        let Some(plan) = plan(self.func, head, body) else {
            return Ok(false);
        };
        let (work, step) = body.split_at(plan.end);
        self.renamed.clone_from(&plan.temporaries);
        self.line("{");
        self.depth += 1;
        for lane in 1..width {
            self.lane = lane;
            for &id in &plan.temporaries {
                self.line(&format!("{} {};", scalar(self.ty(id))?, self.name(id)));
            }
        }
        self.lane = 0;
        for _ in 0..n / width {
            // Capture the cursor before each update. The final iteration
            // uses the original locals so live-outs retain their values.
            for lane in 1..width {
                self.block(head)?;
                self.lane = lane;
                let snapshot = self.name(plan.index);
                self.lane = 0;
                self.line(&format!("{snapshot} = {};", self.name(plan.index)));
                self.block(step)?;
            }
            self.block(head)?;
            for pos in 0..work.len() {
                for lane in (1..width).chain([0]) {
                    self.lane = lane;
                    self.statement(work, pos)?;
                }
            }
            self.block(step)?;
        }
        self.block(head)?;
        self.depth -= 1;
        self.line("}");
        self.renamed.clear();
        Ok(true)
    }
}

fn straight_line(f: &Func) -> bool {
    use StmtKind::*;
    let Some(block) = f.body.as_ref() else {
        return false;
    };
    if f.ret != Ty::Unit
        || f.locals
            .iter()
            .skip(f.params.len())
            .any(|d| !d.ghost && matches!(d.ty, Ty::Array(..)))
    {
        return false;
    }
    let simple = |s: &Stmt| match &s.kind {
        Let { .. } | Ghost(_) | BoundsCheck { .. } => true,
        Assign { place, .. } => {
            !place.proj.is_empty() || !matches!(f.locals[place.local.index()].ty, Ty::Array(..))
        }
        _ => false,
    };
    block.iter().enumerate().all(|(pos, s)| match &s.kind {
        While {
            head, cond, body, ..
        } => fixed::trips(f, &block[..pos], head, cond, body).is_some() && body.iter().all(simple),
        Return { value: None } => pos + 1 == block.len(),
        _ => simple(s),
    })
}

impl Function<'_> {
    // Batch a complete group or leave the first call untouched. Mutable
    // roots must be owned by this caller. Distinct local arrays cannot
    // alias each other or any borrowed parameter. Shared reads may repeat.
    pub(super) fn call_group(&mut self, rest: &[Stmt]) -> Option<()> {
        let width = self.group;
        let run = rest.get(..width)?;
        let StmtKind::Call {
            callee: Callee::Fn(id),
            ..
        } = &run[0].kind
        else {
            return None;
        };
        let target = self.program.func(*id);
        if target.params.len() * width > 64 || !straight_line(target) {
            return None;
        }
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        let mut arguments = Vec::new();
        for stmt in run {
            let StmtKind::Call {
                dst: None,
                callee: Callee::Fn(other),
                args,
                ..
            } = &stmt.kind
            else {
                return None;
            };
            if other != id {
                return None;
            }
            for arg in args {
                let root = match arg {
                    Arg::Mut(p)
                        if p.proj.is_empty()
                            && p.local.index() >= self.func.params.len()
                            && !reads.contains(&p.local)
                            && writes.insert(p.local) =>
                    {
                        p.local
                    }
                    Arg::Shared(p) if p.proj.is_empty() && !writes.contains(&p.local) => {
                        reads.insert(p.local);
                        p.local
                    }
                    _ => return None,
                };
                arguments.push(self.name(root));
            }
        }
        if writes.is_empty() {
            return None;
        }
        self.ops += width;
        self.calls.push((*id, width));
        self.line(&format!(
            "mk_batch{width}_{}({});",
            id.0,
            arguments.join(", ")
        ));
        Some(())
    }
}
