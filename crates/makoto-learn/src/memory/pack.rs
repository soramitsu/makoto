//! Optional code generation on a frozen memory. A single repeated word
//! operation is legal only after checking it over the entire stored domain.
use super::{limit, Block, Model};
use std::collections::HashSet;

const WORK: usize = 1 << 25;
const SOURCE: usize = 1 << 18;

struct Candidate<'a> {
    model: &'a Model,
    // Least significant address pin first, Boolean guards last.
    pins: Vec<usize>,
    answers: Vec<bool>,
}

struct Region {
    index: usize,
    base: i128,
    origin: Vec<u64>,
    // Free low bits. Every interval has size mask + 1 and aligned origin.
    masks: Vec<u64>,
}

impl Candidate<'_> {
    fn value(&self, point: &[u64], left: &mut usize) -> Option<u64> {
        let m = self.model;
        *left = left.checked_sub((self.pins.len() + 1) * m.output as usize)?;
        let mut result = 0;
        for bit in 0..m.output {
            let mut address = 0;
            for (j, &i) in self.pins.iter().enumerate() {
                let shift = if m.axes[i].width == 1 { 0 } else { bit };
                address |= (((point[i] >> shift) & 1) as usize) << j;
            }
            result |= u64::from(self.answers[address]) << bit;
        }
        Some(result)
    }

    fn certify(&self, masks: Vec<u64>, left: &mut usize) -> Option<()> {
        let m = self.model;
        let mut seen = HashSet::new();
        let mut todo = vec![Region {
            index: m.root,
            base: m.base,
            origin: vec![0; masks.len()],
            masks,
        }];
        while let Some(mut r) = todo.pop() {
            let mut point = r.origin.clone();
            let start = self.value(&point, left)?;
            if i128::from(start) != r.base {
                return None;
            }
            // Each candidate output lane depends only on that lane and
            // broadcast guards. On an aligned box, every reachable assignment
            // for that lane occurs at a corner. Record the rises and falls
            // separately so carries cannot disguise different signed changes.
            // Equal signatures and shapes imply identical relative functions
            // even if the same block appears at different absolute origins.
            let mut changes = Vec::new();
            for corner in 0..self.answers.len() {
                for (i, x) in point.iter_mut().enumerate() {
                    *x = r.origin[i] | if corner >> i & 1 == 1 { r.masks[i] } else { 0 };
                }
                let y = self.value(&point, left)?;
                changes.push((y & !start, start & !y));
            }
            let constant = changes.iter().all(|&c| c == (0, 0));
            if !seen.insert((r.index, r.masks.clone(), changes)) {
                continue;
            }
            match m.blocks.get(r.index)? {
                Block::Flat if !constant => return None,
                Block::Flat => (),
                Block::Table(data) => {
                    let len = r.masks.iter().try_fold(1usize, |n, &mask| {
                        n.checked_mul(usize::try_from(mask).ok()?.checked_add(1)?)
                    })?;
                    if data.len() != len {
                        return None;
                    }
                    for (mut k, &v) in data.iter().enumerate() {
                        for i in (0..point.len()).rev() {
                            let len = r.masks[i] as usize + 1;
                            point[i] = r.origin[i] | (k % len) as u64;
                            k /= len;
                        }
                        if i128::from(self.value(&point, left)?) != r.base.checked_add(v)? {
                            return None;
                        }
                    }
                }
                Block::Split {
                    axis,
                    cut,
                    low,
                    high,
                    delta,
                } => {
                    let mask = r.masks.get_mut(*axis)?;
                    if *mask == 0 || *cut != (*mask / 2) + 1 || *low >= r.index || *high >= r.index
                    {
                        return None;
                    }
                    *mask = cut - 1;
                    let mut upper = r.origin.clone();
                    upper[*axis] |= *cut;
                    todo.push(Region {
                        index: *high,
                        base: r.base.checked_add(*delta)?,
                        origin: upper,
                        masks: r.masks.clone(),
                    });
                    r.index = *low;
                    todo.push(r);
                }
            }
        }
        Some(())
    }

    // Shannon expansion of the certified table. Taking guards first permits
    // ordinary conditionals outside the word expressions.
    fn render(
        &self,
        names: &[String],
        pins: &[usize],
        ys: &[bool],
        left: &mut usize,
    ) -> Option<String> {
        let w = self.model.output;
        let zero = format!("0u{w}");
        let ones = format!("u{w}::MAX");
        let Some((&i, rest)) = pins.split_last() else {
            return Some(if ys[0] { ones } else { zero });
        };
        let axis = &self.model.axes[i];
        let x = names.get(axis.column)?;
        let (low, high) = ys.split_at(ys.len() / 2);
        let no = self.render(names, rest, low, left)?;
        let yes = self.render(names, rest, high, left)?;
        let expr = if no == yes {
            no
        } else if axis.width == 1 {
            format!("if {x} {{ {yes} }} else {{ {no} }}")
        } else if no == zero && yes == ones {
            x.clone()
        } else if no == ones && yes == zero {
            format!("(!{x})")
        } else if no == zero {
            format!("({x} & {yes})")
        } else if yes == zero {
            format!("({no} & (!{x}))")
        } else {
            format!("(({x} & {yes}) | ((!{x}) & {no}))")
        };
        *left = left.checked_sub(expr.len())?;
        Some(expr)
    }
}

/// Derive the only possible uniform lane table from the model's own corner
/// entries. Rejecting a packing leaves the original memory untouched.
pub(super) fn expression(m: &Model, names: &[String]) -> Option<String> {
    if !matches!(m.output, 8 | 16 | 32 | 64)
        || m.axes.iter().any(|a| a.width != 1 && a.width != m.output)
    {
        return None;
    }
    let n = m.axes.len();
    let count = 1usize.checked_shl(n.try_into().ok()?)?;
    let mut left = WORK.checked_sub(count.checked_mul((n + 1) * m.output as usize)?)?;
    let mut pins: Vec<_> = (0..n).collect();
    pins.sort_by_key(|&i| m.axes[i].width == 1);
    let masks: Vec<_> = m.axes.iter().map(|a| limit(a.width)).collect();
    let max = limit(m.output);
    let mut answers = Vec::with_capacity(count);
    let mut point = vec![0; n];
    for address in 0..count {
        for (j, &i) in pins.iter().enumerate() {
            point[i] = if address >> j & 1 == 1 { masks[i] } else { 0 };
        }
        let y = m.lookup(&point)?;
        if y != 0 && y != max {
            return None;
        }
        answers.push(y == max);
    }
    let candidate = Candidate {
        model: m,
        pins,
        answers,
    };
    candidate.certify(masks, &mut left)?;
    candidate
        .render(names, &candidate.pins, &candidate.answers, &mut left)
        .filter(|s| s.len() <= SOURCE)
}
