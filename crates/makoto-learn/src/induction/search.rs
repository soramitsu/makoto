//! Bottom-up enumeration modulo typed observational equivalence. The
//! representation is rebuilt from the current distinguishing examples.
//! Hash lookups return the first representative. Vector order breaks ties.
use super::{program::integer, Example, Op, Ranking, Round, Stats, Step};
use makoto_core::{BinOp, IntTy, UnOp};
use std::{collections::HashMap, ops::Range, rc::Rc};

pub(super) const OUT_OF_WORK: &str = "program induction exhausted its work budget";
pub(super) const OUT_OF_SPACE: &str = "program induction exceeded its class storage budget";

type Signature = Rc<[Option<u64>]>;

// Group the typed grammar by the cost paid at the root. Widths are
// 1, 8, 16, 32 or 64, so each has a distinct trailing-zero count.
#[derive(Default)]
struct Rules {
    unary: [Vec<(Op, u32)>; 7],
    binary: [Vec<(Op, u32, u32)>; 7],
    conditional: [bool; 7],
}

fn slot(width: u32) -> usize {
    width.trailing_zeros() as usize
}

pub(super) struct Grammar {
    words: Vec<u32>,
    groups: Vec<Rules>,
    pub(super) residuals: bool,
    pub(super) shift_seeds: Vec<u32>,
}

impl Grammar {
    pub(super) fn new(types: &[u32], output: u32, ranking: Ranking<'_>) -> Self {
        let mut words = types.to_vec();
        // Core shift counts are u32 even when all data words are narrower.
        words.extend([1, output, IntTy::U32.bits()]);
        words.sort_unstable();
        words.dedup();
        let mut groups = Vec::new();
        for &w in &words {
            let mut add = |op, out| {
                let cost = match ranking {
                    Ranking::Size => 1,
                    Ranking::Learned(costs) | Ranking::Adaptive(costs) => costs.cost(op, w, out),
                };
                if groups.len() < cost {
                    groups.resize_with(cost, Rules::default);
                }
                let rules = &mut groups[cost - 1];
                match op {
                    Op::If => rules.conditional[slot(w)] = true,
                    Op::Binary(b, _) => {
                        let rhs = if b.is_shift() { 32 } else { w };
                        rules.binary[slot(w)].push((op, rhs, out));
                    }
                    _ => rules.unary[slot(w)].push((op, out)),
                }
            };
            for &op in UnOp::ALL {
                if matches!(op, UnOp::Not) && w == 1 || matches!(op, UnOp::BitNot) && w != 1 {
                    add(Op::Unary(op), w);
                }
            }
            for &to in &words {
                if w != 1 && to != 1 && to != w {
                    for wrapping in [false, true] {
                        add(Op::Cast { wrapping }, to);
                    }
                }
            }
            for &op in BinOp::ALL {
                if w == 1 && !matches!(op, BinOp::Eq | BinOp::Ne) {
                    continue;
                }
                // Boolean equality uses the same 0/1 comparison.
                let ty = integer(w).unwrap_or(IntTy::U8);
                add(Op::Binary(op, ty), if op.is_comparison() { 1 } else { w });
            }
            add(Op::If, w);
        }
        Self {
            words,
            groups,
            residuals: false,
            shift_seeds: Vec::new(),
        }
    }
}

struct Bank<'a> {
    panel: &'a [&'a Example],
    output: u32,
    fuel: &'a mut usize,
    candidates: usize,
    seen: [HashMap<Signature, usize>; 7],
    code: Vec<Step>,
    values: Vec<Signature>,
    layers: Vec<Range<usize>>,
}

impl Bank<'_> {
    fn spend(&mut self, n: usize) -> Result<(), &'static str> {
        *self.fuel = self.fuel.checked_sub(n).ok_or(OUT_OF_WORK)?;
        Ok(())
    }

    fn insert(&mut self, step: Step) -> Result<Option<usize>, &'static str> {
        self.spend(self.panel.len())?;
        self.candidates += 1;
        let sig: Signature = self
            .panel
            .iter()
            .enumerate()
            .map(|(k, e)| step.eval(&e.row, |i| self.values[i][k]))
            .collect();
        let id = self.code.len();
        let entry = self.seen[slot(step.width)].entry(sig.clone());
        let std::collections::hash_map::Entry::Vacant(entry) = entry else {
            return Ok(None);
        };
        if id >= 1 << 18 || id >= (1 << 22) / self.panel.len() {
            return Err(OUT_OF_SPACE);
        }
        entry.insert(id);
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

    // For a reversible binary root, an operand and the requested answers
    // determine the other operand on the entire witness panel. Only scan
    // the newest layer. Older pairs were already tried when they appeared.
    fn residual_join(&mut self, begin: usize) -> Result<Option<usize>, &'static str> {
        let ty = integer(self.output).expect("unsigned output");
        let mask = u64::MAX >> (64 - self.output);
        let mut needed = Vec::with_capacity(self.panel.len());
        for i in begin..self.code.len() {
            if self.code[i].width != self.output {
                continue;
            }
            for (op, reverse) in [
                (BinOp::AddWrap, false),
                (BinOp::BitXor, false),
                (BinOp::SubWrap, false),
                (BinOp::SubWrap, true),
            ] {
                self.spend(self.panel.len())?;
                needed.clear();
                for (e, &x) in self.panel.iter().zip(self.values[i].iter()) {
                    let Some(x) = x else { break };
                    let y = match op {
                        BinOp::AddWrap => e.answer.wrapping_sub(x),
                        BinOp::BitXor => e.answer ^ x,
                        BinOp::SubWrap if reverse => e.answer.wrapping_add(x),
                        BinOp::SubWrap => x.wrapping_sub(e.answer),
                        _ => unreachable!(),
                    };
                    needed.push(Some(y & mask));
                }
                if needed.len() != self.panel.len() {
                    break; // A strict root cannot use an undefined operand.
                }
                if let Some(&j) = self.seen[slot(self.output)].get(needed.as_slice()) {
                    return self.insert(Step {
                        op: Op::Binary(op, ty),
                        width: self.output,
                        args: if reverse { vec![j, i] } else { vec![i, j] },
                    });
                }
            }
        }
        Ok(None)
    }

    // Look up a final conditional by matching the requested observations
    // on the two subsets a guard induces. This shortcut avoids materializing
    // the Cartesian product of both arms. Conditionals can also occur inside
    // larger expressions via the ordinary enumeration below.
    fn join(&mut self) -> Result<Option<usize>, &'static str> {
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

    // Each operand has positive cost. All referenced layers are complete
    // before we start this layer. With unit costs the traversal (including
    // ties and pair charges) is the original size-ordered traversal.
    fn compose(&mut self, rules: &Rules, operands: usize) -> Result<Option<usize>, &'static str> {
        for i in self.layers[operands].clone() {
            for &(op, width) in &rules.unary[slot(self.code[i].width)] {
                if let Some(id) = self.insert(Step {
                    op,
                    width,
                    args: vec![i],
                })? {
                    return Ok(Some(id));
                }
            }
        }
        for a in 1..operands {
            for i in self.layers[a].clone() {
                let ops = &rules.binary[slot(self.code[i].width)];
                if ops.is_empty() {
                    continue;
                }
                for j in self.layers[operands - a].clone() {
                    self.spend(1)?;
                    for &(op, rhs, width) in ops {
                        if self.code[j].width == rhs {
                            if let Some(id) = self.insert(Step {
                                op,
                                width,
                                args: vec![i, j],
                            })? {
                                return Ok(Some(id));
                            }
                        }
                    }
                }
            }
        }
        if !rules.conditional.contains(&true) {
            return Ok(None);
        }
        for a in 1..operands - 1 {
            for guard in self.layers[a].clone() {
                if self.code[guard].width != 1 {
                    continue;
                }
                for b in 1..operands - a {
                    for yes in self.layers[b].clone() {
                        let width = self.code[yes].width;
                        if !rules.conditional[slot(width)] {
                            continue;
                        }
                        for no in self.layers[operands - a - b].clone() {
                            self.spend(1)?;
                            if self.code[no].width != width {
                                continue;
                            }
                            if let Some(id) = self.insert(Step {
                                op: Op::If,
                                width,
                                args: vec![guard, yes, no],
                            })? {
                                return Ok(Some(id));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn grow(&mut self, types: &[u32], grammar: &Grammar) -> Result<usize, &'static str> {
        // Fields and the literal seeds cost one in both orderings.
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
                .ok_or("no distinguishing input field");
        }
        for &width in &grammar.words {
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
        // A shifted probe that exposed an error supplies a possible shift
        // distance. Like other seeds it still has to fit all witnesses.
        for &distance in &grammar.shift_seeds {
            if let Some(id) = self.insert(Step {
                op: Op::Literal(distance.into()),
                width: 32,
                args: vec![],
            })? {
                return Ok(id);
            }
        }
        self.layers.push(0..self.code.len());
        if let Some(id) = self.join()? {
            return Ok(id);
        }
        for total in 2usize.. {
            let begin = self.code.len();
            for (index, rules) in grammar.groups.iter().take(total - 1).enumerate() {
                let cost = index + 1;
                if let Some(id) = self.compose(rules, total - cost)? {
                    return Ok(id);
                }
            }
            self.layers.push(begin..self.code.len());
            if let Some(id) = self.join()? {
                return Ok(id);
            }
            // A single comparison and its conditional can finish even
            // on small budgets before paying for inverse lookups.
            if grammar.residuals && total >= 3 {
                if let Some(id) = self.residual_join(begin)? {
                    return Ok(id);
                }
            }
            self.spend(total)?;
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
    grammar: &Grammar,
    stats: &mut Stats,
) -> Result<(Vec<Step>, Round), &'static str> {
    let start = *fuel;
    let mut bank = Bank {
        panel,
        output,
        fuel,
        candidates: 0,
        seen: std::array::from_fn(|_| HashMap::new()),
        code: vec![],
        values: vec![],
        layers: vec![Range::default()],
    };
    let result = bank.grow(types, grammar);
    stats.rounds += 1;
    stats.work += start - *bank.fuel;
    stats.candidates += bank.candidates;
    stats.peak_classes = stats.peak_classes.max(bank.code.len());
    result.map(|id| bank.finish(id))
}
