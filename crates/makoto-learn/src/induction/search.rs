//! Bottom-up enumeration modulo typed observational equivalence. The
//! representation is rebuilt from the current distinguishing examples.
//! The hash table is only for membership. Vector order determines all ties.
use super::{program::integer, Example, Op, Round, Step};
use makoto_core::{BinOp, IntTy, UnOp};
use std::{collections::HashSet, ops::Range, rc::Rc};

type Signature = Rc<[Option<u64>]>;

struct Bank<'a> {
    panel: &'a [&'a Example],
    output: u32,
    fuel: &'a mut usize,
    candidates: usize,
    seen: HashSet<(u32, Signature)>,
    code: Vec<Step>,
    values: Vec<Signature>,
    layers: Vec<Range<usize>>,
}

impl Bank<'_> {
    fn spend(&mut self, n: usize) -> Result<(), String> {
        *self.fuel = self
            .fuel
            .checked_sub(n)
            .ok_or("program induction exhausted its work budget")?;
        Ok(())
    }

    fn insert(&mut self, step: Step) -> Result<Option<usize>, String> {
        self.spend(self.panel.len())?;
        self.candidates += 1;
        let sig: Signature = self
            .panel
            .iter()
            .enumerate()
            .map(|(k, e)| step.eval(&e.row, |i| self.values[i][k]))
            .collect();
        if !self.seen.insert((step.width, sig.clone())) {
            return Ok(None);
        }
        let id = self.code.len();
        if id >= 1 << 18 || id >= (1 << 22) / self.panel.len() {
            return Err("program induction exceeded its class storage budget".into());
        }
        let exact = step.width == self.output
            && self
                .panel
                .iter()
                .zip(sig.iter())
                .all(|(e, &v)| v == Some(e.answer));
        self.code.push(step);
        self.values.push(sig);
        Ok(exact.then_some(id))
    }

    // Look up a final conditional by matching the requested observations
    // on the two subsets a guard induces. This shortcut avoids materializing
    // the Cartesian product of both arms. Conditionals can also occur inside
    // larger expressions via the ordinary enumeration below.
    fn join(&mut self) -> Result<Option<usize>, String> {
        for guard in 0..self.code.len() {
            if self.code[guard].width != 1 || self.values[guard].contains(&None) {
                continue;
            }
            let mut arms = [None, None];
            for branch in 0..self.code.len() {
                self.spend(1)?;
                if self.code[branch].width != self.output {
                    continue;
                }
                self.spend(self.panel.len())?;
                let mut ok = [true, true];
                for (k, e) in self.panel.iter().enumerate() {
                    if self.values[branch][k] != Some(e.answer) {
                        ok[usize::from(self.values[guard][k] == Some(1))] = false;
                    }
                }
                for side in 0..2 {
                    if ok[side] {
                        arms[side].get_or_insert(branch);
                    }
                }
                if let [Some(no), Some(yes)] = arms {
                    return self.insert(Step {
                        op: Op::If,
                        width: self.output,
                        args: vec![guard, yes, no],
                    });
                }
            }
        }
        Ok(None)
    }

    fn grow(&mut self, types: &[u32]) -> Result<usize, String> {
        let mut words = types.to_vec();
        // Core shift counts are u32 even when all data words are narrower.
        words.extend([1, self.output, IntTy::U32.bits()]);
        words.sort_unstable();
        words.dedup();
        // Use one representative per typed behavior, in increasing syntax
        // size. Only the small literal seeds are supplied. Larger constants
        // can be constructed, or observed directly for a constant function.
        for (i, &width) in types.iter().enumerate() {
            if let Some(id) = self.insert(Step {
                op: Op::Field(i),
                width,
                args: vec![],
            })? {
                return Ok(id);
            }
        }
        if types.is_empty() {
            let value = self.panel[0].answer;
            return self
                .insert(Step {
                    op: Op::Literal(value),
                    width: self.output,
                    args: vec![],
                })?
                .ok_or_else(|| "no distinguishing input field".into());
        }
        for &width in &words {
            for x in [0, 1] {
                if let Some(id) = self.insert(Step {
                    op: Op::Literal(x),
                    width,
                    args: vec![],
                })? {
                    return Ok(id);
                }
            }
        }
        self.layers.push(0..self.code.len());
        if let Some(id) = self.join()? {
            return Ok(id);
        }
        for size in 2usize.. {
            let begin = self.code.len();
            for i in self.layers[size - 1].clone() {
                let width = self.code[i].width;
                for &op in UnOp::ALL {
                    let valid = match op {
                        UnOp::Not => width == 1,
                        UnOp::BitNot => width != 1,
                        UnOp::Neg => false,
                    };
                    if valid {
                        if let Some(id) = self.insert(Step {
                            op: Op::Unary(op),
                            width,
                            args: vec![i],
                        })? {
                            return Ok(id);
                        }
                    }
                }
                for &to in &words {
                    if width == 1 || to == 1 || to == width {
                        continue;
                    }
                    for wrapping in [false, true] {
                        if let Some(id) = self.insert(Step {
                            op: Op::Cast { wrapping },
                            width: to,
                            args: vec![i],
                        })? {
                            return Ok(id);
                        }
                    }
                }
            }
            for a in 1..size - 1 {
                for i in self.layers[a].clone() {
                    let w = self.code[i].width;
                    for j in self.layers[size - 1 - a].clone() {
                        self.spend(1)?;
                        for &op in BinOp::ALL {
                            if (w == 1 && !matches!(op, BinOp::Eq | BinOp::Ne))
                                || self.code[j].width != if op.is_shift() { 32 } else { w }
                            {
                                continue;
                            }
                            let width = if op.is_comparison() { 1 } else { w };
                            // Equality of two bools uses the same 0/1 comparison.
                            let ty = integer(w).unwrap_or(IntTy::U8);
                            if let Some(id) = self.insert(Step {
                                op: Op::Binary(op, ty),
                                width,
                                args: vec![i, j],
                            })? {
                                return Ok(id);
                            }
                        }
                    }
                }
            }
            for a in 1..size - 2 {
                for guard in self.layers[a].clone() {
                    if self.code[guard].width != 1 {
                        continue;
                    }
                    for b in 1..size - 1 - a {
                        for yes in self.layers[b].clone() {
                            let width = self.code[yes].width;
                            for no in self.layers[size - 1 - a - b].clone() {
                                self.spend(1)?;
                                if self.code[no].width != width {
                                    continue;
                                }
                                if let Some(id) = self.insert(Step {
                                    op: Op::If,
                                    width,
                                    args: vec![guard, yes, no],
                                })? {
                                    return Ok(id);
                                }
                            }
                        }
                    }
                }
            }
            self.layers.push(begin..self.code.len());
            if let Some(id) = self.join()? {
                return Ok(id);
            }
            self.spend(size)?;
        }
        unreachable!()
    }

    // Drop every unused class and renumber the shared subexpressions.
    fn finish(&self, root: usize) -> (Vec<Step>, Round) {
        let mut live = vec![false; root + 1];
        live[root] = true;
        for i in (0..=root).rev() {
            if live[i] {
                for &j in &self.code[i].args {
                    live[j] = true;
                }
            }
        }
        let mut code = vec![];
        let mut ids = vec![0; root + 1];
        for (i, used) in live.into_iter().enumerate() {
            if used {
                let mut step = self.code[i].clone();
                for j in &mut step.args {
                    *j = ids[*j];
                }
                ids[i] = code.len();
                code.push(step);
            }
        }
        let round = Round {
            witnesses: self.panel.len(),
            candidates: self.candidates,
            classes: self.code.len(),
            instructions: code.len(),
        };
        (code, round)
    }
}

pub(super) fn solve(
    types: &[u32],
    output: u32,
    panel: &[&Example],
    fuel: &mut usize,
) -> Result<(Vec<Step>, Round), String> {
    let mut bank = Bank {
        panel,
        output,
        fuel,
        candidates: 0,
        seen: HashSet::new(),
        code: vec![],
        values: vec![],
        layers: vec![Range::default()],
    };
    let id = bank.grow(types)?;
    Ok(bank.finish(id))
}
