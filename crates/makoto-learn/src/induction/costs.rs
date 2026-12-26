//! Typed operator frequencies from solved tasks. Only live instructions
//! count, once per node of the recovered program, independent of field names,
//! literal values, observations and the number of counterexample rounds.
use super::{Op, Program};
use std::{collections::BTreeMap, fmt::Write, sync::OnceLock};

// Source width (arm width for if), result width and operator spelling.
// Shift counts are always u32. A comparison on booleans has source width 1.
type Key = (u32, u32, &'static str);

/// Positive integer costs for a frozen induction search.
#[derive(Clone, Debug)]
pub struct Costs {
    costs: BTreeMap<Key, usize>,
    unseen: usize,
}

impl Costs {
    /// Learn from previously solved tasks, without querying the new teacher.
    /// With add-one smoothing, the probability ratio of the mode to an
    /// operator with count n is (max + 1) / (n + 1). Charge one plus the
    /// ceiling of its base-two logarithm, capped at four. No floating-point
    /// rounding or frequency cutoff can exclude a production.
    pub fn train<'a>(programs: impl IntoIterator<Item = &'a Program>) -> Result<Self, String> {
        let mut counts = BTreeMap::new();
        for p in programs {
            for step in p.steps() {
                let input = match step.op {
                    Op::Field(_) | Op::Literal(_) => continue,
                    Op::If => step.width,
                    _ => p.steps()[step.args[0]].width,
                };
                let key = (input, step.width, step.op.name());
                // Start at one for the common smoothing pseudocount.
                let n = counts.entry(key).or_insert(1u64);
                *n = n.checked_add(1).ok_or("operator count overflow")?;
            }
        }
        let largest = *counts
            .values()
            .max()
            .ok_or("no operators in training programs")?;
        let cost = |count: u64| {
            let ratio = largest.div_ceil(count);
            1 + (u64::BITS - (ratio - 1).leading_zeros()).min(3) as usize
        };
        let unseen = cost(1);
        Ok(Self {
            costs: counts
                .into_iter()
                .map(|(k, n)| (k, cost(n)))
                .filter(|&(_, c)| c != unseen)
                .collect(),
            unseen,
        })
    }

    /// Fit the fixed corpus once using the original size-ordered learner.
    /// Each task supplies only scalar observations and a label oracle.
    pub fn builtin() -> Self {
        static BUILTIN: OnceLock<Costs> = OnceLock::new();
        BUILTIN
            .get_or_init(|| {
                let programs =
                    primitives().expect("the primitive induction corpus must be solvable");
                Self::train(&programs).expect("primitive programs contain operators")
            })
            .clone()
    }

    pub(super) fn cost(&self, op: Op, input: u32, output: u32) -> usize {
        if matches!(op, Op::Field(_) | Op::Literal(_)) {
            return 1;
        }
        self.costs
            .get(&(input, output, op.name()))
            .copied()
            .unwrap_or(self.unseen)
    }

    /// Canonical cost table for reporting and reproducible identification.
    pub fn table(&self) -> String {
        let mut text = format!(
            "induction-costs/1 smoothing=1 seed=1 unseen={}\n",
            self.unseen
        );
        for ((input, output, op), cost) in &self.costs {
            writeln!(text, "{input} {output} {op} {cost}").unwrap();
        }
        text
    }
}

fn primitives() -> Result<Vec<Program>, String> {
    let mut programs = vec![];
    let mut solve = |rows: &[Vec<u64>], widths: &[u32], output, f: &dyn Fn(&[u64]) -> u64| {
        let labels: Vec<_> = rows.iter().map(|x| f(x)).collect();
        let p = super::learn(rows, widths, &labels, output, |x| Ok(f(x)))?;
        programs.push(p);
        Ok::<(), String>(())
    };
    let mask = |w: u32| u64::MAX >> (64 - w);
    for w in [8, 16, 32, 64] {
        let max = mask(w);
        let pairs = [
            vec![21, 34],
            vec![max - 4, 7],
            vec![max / 3, max / 5],
            vec![1, max],
            vec![max, 1],
            vec![0, 0],
            vec![max, max],
        ];
        for op in [
            u64::wrapping_add,
            u64::wrapping_sub,
            u64::wrapping_mul,
            |a, b| a & b,
            |a, b| a | b,
            |a, b| a ^ b,
        ] {
            solve(&pairs, &[w, w], w, &|x| op(x[0], x[1]) & max)?;
        }
        let unary: Vec<_> = pairs.iter().map(|p| vec![p[0]]).collect();
        solve(&unary, &[w], w, &|x| !x[0] & max)?;
        for to in [w / 2, w * 2].into_iter().filter(|n| (8..=64).contains(n)) {
            solve(&unary, &[w], to, &|x| x[0] & mask(to))?;
        }
        let shifts: Vec<_> = pairs
            .iter()
            .map(|p| vec![p[0], p[1] % u64::from(w)])
            .collect();
        solve(&shifts, &[w, 32], w, &|x| (x[0] << x[1]) & max)?;
        solve(&shifts, &[w, 32], w, &|x| x[0] >> x[1])?;
        let choices: Vec<_> = pairs
            .iter()
            .flat_map(|p| [vec![0, p[0], p[1]], vec![1, p[0], p[1]]])
            .collect();
        solve(&choices, &[1, w, w], w, &|x| {
            if x[0] == 1 {
                x[1]
            } else {
                x[2]
            }
        })?;
    }
    Ok(programs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{BinOp, IntTy, UnOp};

    #[test]
    fn builtin_is_reproducible_from_size_solutions() {
        let mut corpus = primitives().unwrap();
        assert_eq!(corpus.len(), 46);
        corpus.reverse();
        let costs = Costs::train(&corpus).unwrap();
        assert_eq!(costs.table(), Costs::builtin().table());
        assert_eq!(costs.costs.len(), 46);
        let add = Op::Binary(BinOp::Add, IntTy::U8);
        let wrapping = Op::Binary(BinOp::AddWrap, IntTy::U8);
        assert_eq!(costs.cost(wrapping, 8, 8), 1);
        assert_eq!(costs.cost(add, 8, 8), 2);
        assert_eq!(costs.cost(Op::Unary(UnOp::BitNot), 8, 8), 1);
        assert_eq!(costs.cost(Op::Unary(UnOp::Not), 1, 1), 2);
        assert_eq!(costs.cost(Op::Cast { wrapping: false }, 8, 16), 1);
        assert_eq!(costs.cost(Op::Cast { wrapping: false }, 8, 32), 2);
    }

    #[test]
    fn relative_frequencies_change_priorities_without_excluding_operators() {
        assert!(Costs::train([]).is_err());
        let corpus = primitives().unwrap();
        let op = |i: usize| corpus[i].steps().last().unwrap().op;
        let data = [7, 3, 1]
            .into_iter()
            .enumerate()
            .flat_map(|(i, n)| std::iter::repeat_n(&corpus[i], n));
        let costs = Costs::train(data).unwrap();
        assert_eq!([0, 1, 2, 3].map(|i| costs.cost(op(i), 8, 8)), [1, 2, 3, 4]);
        assert_eq!(costs.cost(op(0), 16, 16), 4);
        assert_eq!(costs.cost(Op::Literal(0), 8, 8), 1);
        assert_ne!(costs.table(), Costs::builtin().table());
    }
}
