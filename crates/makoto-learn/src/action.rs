//! Learn one discrete action from an unsigned record. The caller supplies
//! action IDs and interprets the leaves, including any effects of an action.
use crate::bit_tree::{self, Bit};
use crate::{discover, search, Architecture, Bounds, Config, Model, Objective, Sample, Tree};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    Bit(Bit),
    AtLeast { column: usize, value: u64 },
}

impl Test {
    fn evaluate(self, row: &[u64]) -> Option<bool> {
        match self {
            Self::Bit(b) => Some(row.get(b.column)?.checked_shr(b.bit)? & 1 != 0),
            Self::AtLeast { column, value } => Some(*row.get(column)? >= value),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Leaf(u64),
    Split {
        test: Test,
        low: Box<Action>,
        high: Box<Action>,
    },
}

impl Action {
    /// Read only the fields tested along the selected path.
    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        let mut node = self;
        loop {
            node = match node {
                Self::Leaf(label) => return Some(*label),
                Self::Split { test, low, high } => {
                    if test.evaluate(row)? {
                        high
                    } else {
                        low
                    }
                }
            };
        }
    }

    fn lower(tree: &Tree, tests: &[Test]) -> Option<Self> {
        Some(match tree {
            Tree::Leaf(label) => Self::Leaf(u8::try_from(*label).ok()?.into()),
            Tree::Split {
                feature,
                threshold: 0,
                left,
                right,
            } => Self::Split {
                test: *tests.get(*feature)?,
                low: Box::new(Self::lower(left, tests)?),
                high: Box::new(Self::lower(right, tests)?),
            },
            _ => return None,
        })
    }
}

// Prepend one thermometer word per 64-bit field. Bit i means x >= 2^i.
// Prefer these monotone tests on ties. Pack the original fields together
// so a record of booleans or bytes doesn't need a second wide allocation.
fn support(rows: &[Vec<u64>], widths: &[u32], labels: &[u64]) -> Result<Vec<Test>, String> {
    if !widths.contains(&64) {
        let graph = discover::learn(rows, widths, labels, 8)?;
        return Ok(graph.active().into_iter().map(Test::Bit).collect());
    }
    bit_tree::check(rows, widths, labels, 8)?;
    let counters: Vec<_> = widths
        .iter()
        .enumerate()
        .filter_map(|(i, &w)| (w == 64).then_some(i))
        .collect();
    let bits = widths.iter().sum::<u32>() as usize;
    let words = counters.len() + bits.div_ceil(64);
    let mut packed = Vec::with_capacity(rows.len());
    for row in rows {
        let mut data = vec![0; words];
        for (i, &column) in counters.iter().enumerate() {
            data[i] = u64::MAX
                .checked_shr(row[column].leading_zeros())
                .unwrap_or(0);
        }
        let mut offset = 64 * counters.len();
        for (&x, &width) in row.iter().zip(widths) {
            let (i, shift) = (offset / 64, offset % 64);
            data[i] |= x << shift;
            if shift + width as usize > 64 {
                data[i + 1] = x >> (64 - shift);
            }
            offset += width as usize;
        }
        packed.push(data);
    }
    let graph = discover::learn(&packed, &vec![64; words], labels, 8)?;
    let raw: Vec<_> = widths
        .iter()
        .enumerate()
        .flat_map(|(column, &width)| (0..width).map(move |bit| Bit { column, bit }))
        .collect();
    Ok(graph
        .active()
        .into_iter()
        .map(|b| {
            if let Some(&column) = counters.get(b.column) {
                Test::AtLeast {
                    column,
                    value: 1 << b.bit,
                }
            } else {
                Test::Bit(raw[64 * (b.column - counters.len()) + b.bit as usize])
            }
        })
        .collect())
}

/// Fit byte-valued actions exactly on the supplied rows. Each column has a
/// width in 1..=64. Each 64-bit column contributes another 64 threshold
/// features toward the limits of [`discover::learn`]. Discovery needs
/// complete coverage of each selected local truth table. The union may
/// contain at most 16 tests. Tree search uses up to 4,096 distinct projected
/// rows and depth eight. Always check unseen records separately.
pub fn fit(rows: &[Vec<u64>], widths: &[u32], labels: &[u64]) -> Result<Action, String> {
    let tests = support(rows, widths, labels)?;
    if tests.is_empty() {
        return Ok(Action::Leaf(labels[0]));
    }
    if tests.len() > 16 {
        return Err("action tree needs more than 16 tests".into());
    }
    let mut distinct = BTreeMap::new();
    for (row, &label) in rows.iter().zip(labels) {
        let x = tests
            .iter()
            .map(|t| t.evaluate(row).map(i64::from))
            .collect::<Option<Vec<_>>>()
            .ok_or("invalid action test")?;
        distinct.insert(x, label as i64);
    }
    let samples: Vec<_> = distinct.into_iter().map(|(x, y)| Sample { x, y }).collect();
    let result = search(
        &samples,
        &vec![Bounds { min: 0, max: 1 }; tests.len()],
        Bounds { min: 0, max: 255 },
        Config {
            architecture: Architecture::Tree,
            objective: Objective::Size,
            max_error: 0,
        },
    )?;
    let Some(Model::Tree(tree)) = result.ranked.first().map(|c| &c.model) else {
        return Err("no exact action tree within search bounds".into());
    };
    let action = Action::lower(tree, &tests).ok_or("invalid binary action tree")?;
    if rows
        .iter()
        .zip(labels)
        .any(|(row, &y)| action.predict(row) != Some(y))
    {
        return Err("action tree failed observation replay".into());
    }
    Ok(action)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_records_and_counter_boundaries() {
        let mut rows = vec![];
        let mut labels = vec![];
        let boundary = 1u64 << 32;
        for noise in [0, u64::MAX] {
            for x in [0, boundary - 1, boundary, boundary * 2, u64::MAX] {
                for flag in [0, 128] {
                    let mut row = vec![noise; 64];
                    row.extend([flag, x, noise]);
                    rows.push(row);
                    labels.push(if x >= boundary { 17 } else { flag });
                }
            }
        }
        let mut widths = vec![64; 64];
        widths.extend([8, 64, 64]);
        let model = fit(&rows, &widths, &labels).unwrap();
        for x in [10, boundary - 2, boundary + 1, 1 << 63] {
            let mut row = vec![x; 64];
            row.extend([255, x, 0]);
            assert_eq!(
                model.predict(&row),
                Some(if x >= boundary { 17 } else { 128 })
            );
        }
        assert_eq!(model.predict(&[]), None);
    }

    #[test]
    fn isolated_threshold_is_not_a_bit_test() {
        let rows = [vec![0], vec![7], vec![8], vec![16], vec![u64::MAX]];
        assert_eq!(
            fit(&rows, &[64], &[1, 1, 255, 255, 255]).unwrap(),
            Action::Split {
                test: Test::AtLeast {
                    column: 0,
                    value: 8
                },
                low: Box::new(Action::Leaf(1)),
                high: Box::new(Action::Leaf(255)),
            }
        );
    }

    #[test]
    fn raw_bit_across_a_packed_word_boundary() {
        let rows = [0, 1 << 62, 1 << 63, u64::MAX].map(|x| vec![2, x, 253]);
        assert_eq!(
            fit(&rows, &[2, 64, 8], &[0, 1, 0, 1]).unwrap(),
            Action::Split {
                test: Test::Bit(Bit { column: 1, bit: 62 }),
                low: Box::new(Action::Leaf(0)),
                high: Box::new(Action::Leaf(1)),
            }
        );
    }

    #[test]
    fn constants_conflicts_and_ranges() {
        let rows = [vec![0], vec![0]];
        assert_eq!(fit(&rows, &[1], &[7, 7]).unwrap(), Action::Leaf(7));
        assert!(fit(&rows, &[64], &[0, 1]).is_err());
        assert!(fit(&rows, &[1], &[256, 256]).is_err());
        assert!(fit(&[], &[64], &[]).is_err());
        assert!(fit(&[vec![2, 0]], &[1, 64], &[0]).is_err());
    }
}
