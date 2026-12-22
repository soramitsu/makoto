//! Build a dictionary of translated response blocks from whole-record queries.
//! Two regions can share storage when their shapes and sampled differences
//! agree. This is a hypothesis. Replay every observation before accepting it.
use super::{limit, Axis, Block, Model};
use crate::interventions::support;
use std::collections::BTreeMap;

const QUERIES: usize = 65_536;
const PAGE: u128 = 256;

struct Builder<'a> {
    model: Model,
    full: Vec<u64>,
    teacher: &'a mut dyn FnMut(&[u64]) -> Result<u64, String>,
    cache: BTreeMap<Vec<u64>, i128>,
    dictionary: BTreeMap<(Vec<u64>, Vec<i128>), usize>,
}

impl Builder<'_> {
    fn query(&mut self, point: &[u64]) -> Result<i128, String> {
        if let Some(&y) = self.cache.get(point) {
            return Ok(y);
        }
        if self.model.queries >= QUERIES || self.cache.len().saturating_mul(point.len()) >= 1 << 23
        {
            return Err("response memory exhausted its query or storage budget".into());
        }
        for (a, &x) in self.model.axes.iter().zip(point) {
            self.full[a.column] = x;
        }
        let y = (self.teacher)(&self.full)?;
        if y > limit(self.model.output) {
            return Err("response exceeds result width".into());
        }
        self.model.queries += 1;
        self.cache.insert(point.to_vec(), y.into());
        Ok(y.into())
    }

    // Pick a slice with a strong response. Locate a crossing of the halfway
    // *answer*, which need not be near the middle of the input interval.
    fn boundary(
        &mut self,
        axis: usize,
        lo: &[u64],
        hi: &[u64],
        mut context: Vec<u64>,
    ) -> Result<u64, String> {
        let (mut a, mut b) = (lo[axis], hi[axis]);
        if b - a == 1 {
            return Ok(b);
        }
        let mut best = 0;
        let mut start = 0;
        let max: Vec<_> = self.model.axes.iter().map(|x| limit(x.width)).collect();
        for mut row in [context.clone(), vec![0; lo.len()], max] {
            row[axis] = a;
            let left = self.query(&row)?;
            row[axis] = b;
            let change = (self.query(&row)? - left).abs();
            if change > best {
                best = change;
                start = left;
                context = row;
            }
        }
        while b - a > 1 {
            let mid = a + (b - a) / 2;
            context[axis] = mid;
            if (self.query(&context)? - start).abs() * 2 >= best {
                b = mid;
            } else {
                a = mid;
            }
        }
        Ok(b)
    }

    fn build(&mut self, lo: &[u64], hi: &[u64], depth: usize) -> Result<usize, String> {
        if depth > 256 {
            return Err("response memory exceeded the subdivision budget".into());
        }
        let shape: Vec<_> = lo.iter().zip(hi).map(|(&a, &b)| b - a).collect();
        let size = shape
            .iter()
            .fold(1u128, |p, &s| p.saturating_mul(u128::from(s) + 1));
        let base = self.query(lo)?;
        let mut signature = Vec::new();
        let mut choice = None;
        if size <= PAGE {
            // Small regions are observed exhaustively, including irregular
            // maps for which essentially every answer needs its own slot.
            let mut point = lo.to_vec();
            for _ in 0..size {
                signature.push(self.query(&point)? - base);
                for j in (0..lo.len()).rev() {
                    if point[j] < hi[j] {
                        point[j] += 1;
                        break;
                    }
                    point[j] = lo[j];
                }
            }
        } else {
            // Sample opposing edges and interiors at identical relative
            // locations across regions. Order by scalar response contrast.
            let mut state = 37u64;
            for k in 0..6 {
                let mut row: Vec<_> = shape
                    .iter()
                    .enumerate()
                    .map(|(j, &s)| {
                        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                        match k {
                            0 => lo[j],
                            1 => hi[j],
                            _ => lo[j] + (u128::from(state) % (u128::from(s) + 1)) as u64,
                        }
                    })
                    .collect();
                signature.push(self.query(&row)? - base);
                for (j, &span) in shape.iter().enumerate() {
                    if span == 0 {
                        continue;
                    }
                    let x = row[j];
                    row[j] = lo[j];
                    let first = self.query(&row)?;
                    row[j] = hi[j];
                    let last = self.query(&row)?;
                    row[j] = x;
                    signature.extend([first - base, last - base]);
                    let contrast = (last - first).abs();
                    let score = (contrast, span == 1, span);
                    if choice.as_ref().is_none_or(|(old, _, _)| score > *old) {
                        choice = Some((score, j, row.clone()));
                    }
                }
            }
        }
        let key = (shape, signature);
        if let Some(&id) = self.dictionary.get(&key) {
            self.model.reused += 1;
            return Ok(id);
        }
        let block = if key.1.iter().all(|&v| v == 0) {
            Block::Flat
        } else if size <= PAGE {
            Block::Table(key.1.clone())
        } else {
            let (_, axis, context) = choice.ok_or("no varying response axis")?;
            let pivot = self.boundary(axis, lo, hi, context)?;
            let mut left = hi.to_vec();
            left[axis] = pivot - 1;
            let mut right = lo.to_vec();
            right[axis] = pivot;
            let delta = self.query(&right)? - base;
            let low = self.build(lo, &left, depth + 1)?;
            let high = self.build(&right, hi, depth + 1)?;
            Block::Split {
                axis,
                cut: pivot - lo[axis],
                low,
                high,
                delta,
            }
        };
        let id = self.model.blocks.len();
        self.model.blocks.push(block);
        self.dictionary.insert(key, id);
        Ok(id)
    }
}

/// Fit an independent memory. No source syntax, names, holdouts or code
/// generation are used here. The callback labels complete anonymous rows.
pub fn learn(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
) -> Result<Model, String> {
    if rows.len() < 2
        || rows.len() != labels.len()
        || widths.is_empty()
        || !(1..=64).contains(&output)
        || widths.iter().any(|w| !(1..=64).contains(w))
        || labels.iter().any(|&v| v > limit(output))
        || rows
            .iter()
            .any(|r| r.len() != widths.len() || r.iter().zip(widths).any(|(&x, &w)| x > limit(w)))
    {
        return Err("invalid response memory observations".into());
    }
    let zero = vec![0; widths.len()];
    let mut tape = Vec::new();
    let mut ask = |row: &[u64]| {
        if tape.len() >= QUERIES {
            return Err("response memory exceeded the field query budget".to_string());
        }
        let y = teacher(row)?;
        if y > limit(output) {
            return Err("response exceeds result width".into());
        }
        tape.push(y);
        Ok(i128::from(y))
    };
    let base = ask(&zero)?;
    let columns = support(rows, labels, base, &mut ask)?;
    let axes: Vec<_> = columns
        .iter()
        .map(|&column| Axis {
            column,
            width: widths[column],
        })
        .collect();
    let lo = vec![0; axes.len()];
    let hi: Vec<_> = axes.iter().map(|a| limit(a.width)).collect();
    let model = Model {
        axes,
        output,
        blocks: vec![],
        root: 0,
        base,
        queries: tape.len(),
        reused: 0,
    };
    let mut builder = Builder {
        model,
        teacher: &mut teacher,
        cache: BTreeMap::new(),
        full: zero.clone(),
        dictionary: BTreeMap::new(),
    };
    builder.cache.insert(lo.clone(), base);
    builder.model.root = builder.build(&lo, &hi, 0)?;
    let model = builder.model;
    // Verify every merge using all the evidence, including queries made
    // while deciding which fields mattered. No new teacher calls on replay.
    if rows
        .iter()
        .zip(labels)
        .any(|(r, &y)| model.predict(r) != Some(y))
        || builder
            .cache
            .iter()
            .any(|(r, &y)| model.lookup(r).map(i128::from) != Some(y))
    {
        return Err("response memory disagrees with a training observation".into());
    }
    let mut answers = tape[1..].iter();
    let again = support(rows, labels, base, &mut |row| {
        let &y = answers.next().ok_or("unexpected field intervention")?;
        if model.predict(row) != Some(y) {
            return Err("response memory disagrees with a field intervention".into());
        }
        Ok(i128::from(y))
    })?;
    if answers.next().is_some() || again != columns {
        return Err("field intervention replay changed".into());
    }
    Ok(model)
}
