//! Split the inputs into regions with one formula each.
//!
//! First find affine pieces from nearby observations, without assuming where
//! their boundaries lie. A piece must predict more observations than it has
//! coefficients. Then grow a tree of exact cuts that assigns every row to a
//! piece explaining it. If that fails, cover one direction at a time with the
//! longest intervals that a single formula can fit within the budget.

use super::{algebra, compact, monomials, Config, Cut, Formula, Model, MAX_LEAVES};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Pieces {
    pub models: Vec<Model>,
    pub unexplained: Vec<usize>,
}

const MAX_SEEDS: usize = 128;
const MAX_PLANES: usize = 12;
const MAX_DEPTH: usize = 8;

struct Data<'a> {
    rows: &'a [Vec<BigInt>],
    labels: &'a [BigInt],
    config: &'a Config,
}

pub(super) fn search(rows: &[Vec<BigInt>], labels: &[BigInt], config: &Config) -> Pieces {
    let data = Data {
        rows,
        labels,
        config,
    };
    let mut result = Pieces::default();
    let (planes, unexplained) = data.planes();
    if unexplained.is_empty() && planes.len() > 1 {
        if let Some(model) = data.tree(&planes) {
            result.models.push(model);
        }
    }
    if result.models.is_empty() || config.accurate {
        let arity = rows[0].len();
        let degrees = match arity {
            1 => 1..=3,
            2..=4 => 1..=2,
            _ => 1..=1,
        };
        for degree in degrees {
            let found: Vec<Model> = directions(arity, &[])
                .iter()
                .filter_map(|d| data.segments(d, degree))
                .collect();
            let done = !found.is_empty();
            result.models.extend(found);
            if done {
                break;
            }
        }
    }
    // A tree with as many choices as observations predicts nothing.
    result.models.retain(|m| parameters(m) < rows.len());
    if result.models.is_empty() {
        result.unexplained = unexplained;
    }
    result
}

fn parameters(m: &Model) -> usize {
    match m {
        Model::Leaf(f) => f.terms.len() + 1 + usize::from(!f.divisor.is_one()),
        Model::Split { below, above, .. } => 1 + parameters(below) + parameters(above),
    }
}

/// Make the weights coprime with a positive leading entry. Parallel cuts then
/// compare equal.
fn primitive(mut w: Vec<BigInt>) -> Option<Vec<BigInt>> {
    let g = w.iter().fold(BigInt::zero(), |g, x| algebra::gcd(&g, x));
    let lead = w.iter().find(|x| !x.is_zero())?;
    let g = if lead.is_negative() { -g } else { g };
    for x in &mut w {
        *x = &*x / &g;
    }
    Some(w)
}

/// Weights and constant of `p - q` scaled by both divisors.
fn difference(p: &Formula, q: &Formula, arity: usize) -> (Vec<BigInt>, BigInt) {
    let mut w = vec![BigInt::zero(); arity];
    for (f, scale) in [(p, q.divisor.clone()), (q, -&p.divisor)] {
        for (powers, c) in &f.terms {
            let j = powers.iter().position(|&e| e != 0).expect("affine term");
            w[j] += c * &scale;
        }
    }
    (w, &p.constant * &q.divisor - &q.constant * &p.divisor)
}

/// Coordinate axes, then sums and differences of pairs, then the directions
/// in which two pieces change places.
fn directions(arity: usize, planes: &[Formula]) -> Vec<Vec<BigInt>> {
    let unit =
        |j: usize| -> Vec<BigInt> { (0..arity).map(|k| BigInt::from(u8::from(j == k))).collect() };
    let mut all: Vec<Vec<BigInt>> = (0..arity).map(unit).collect();
    let mut rest = BTreeSet::new();
    if arity <= 6 {
        for i in 0..arity {
            for j in i + 1..arity {
                for sign in [-1, 1] {
                    let mut w = unit(i);
                    w[j] = sign.into();
                    rest.insert((w.iter().map(BigInt::bits).sum::<u64>(), w));
                }
            }
        }
    }
    for (i, p) in planes.iter().enumerate() {
        for q in &planes[i + 1..] {
            if let Some(w) = primitive(difference(p, q, arity).0) {
                if !all.contains(&w) {
                    rest.insert((w.iter().map(BigInt::bits).sum(), w));
                }
            }
        }
    }
    all.extend(rest.into_iter().map(|(_, w)| w));
    all
}

/// The integer limit in `(low, high]` where two continuous pieces meet.
fn crossing(w: &[BigInt], low: &BigInt, high: &BigInt, p: &Formula, q: &Formula) -> Option<BigInt> {
    if p.degree() > 1 || q.degree() > 1 {
        return None;
    }
    let (d, c) = difference(p, q, w.len());
    if primitive(d.clone())? != w {
        return None;
    }
    let j = w.iter().position(|x| !x.is_zero())?;
    let k = &d[j] / &w[j];
    let (n, k) = if k.is_negative() { (c, -k) } else { (-c, k) };
    let x = algebra::ceil(&n, &k);
    (*low < x && x <= *high).then_some(x)
}

/// Without a crossing only the gap is known.
fn middle(low: &BigInt, high: &BigInt) -> BigInt {
    low + (high - low + 1u8) / 2u8
}

fn balanced(mut cuts: Vec<Cut>, mut models: Vec<Model>) -> Model {
    if cuts.is_empty() {
        return models.remove(0);
    }
    let middle = cuts.len() / 2;
    let right = cuts.split_off(middle + 1);
    let cut = cuts.pop().expect("a middle cut");
    let above = models.split_off(middle + 1);
    Model::Split {
        cut,
        below: Box::new(balanced(cuts, models)),
        above: Box::new(balanced(right, above)),
    }
}

impl Data<'_> {
    fn subset(&self, rows: &[usize]) -> (Vec<Vec<BigInt>>, Vec<BigInt>) {
        rows.iter()
            .map(|&i| (self.rows[i].clone(), self.labels[i].clone()))
            .unzip()
    }

    fn fits(&self, f: &Formula, i: usize) -> bool {
        compact::explains(
            f,
            std::slice::from_ref(&self.rows[i]),
            std::slice::from_ref(&self.labels[i]),
            self.config,
        )
    }

    /// Affine pieces that together explain every row, and the rows left over
    /// when no such set was found.
    fn planes(&self) -> (Vec<Formula>, Vec<usize>) {
        let arity = self.rows[0].len();
        let features = monomials(arity, 1);
        let matrix = compact::matrix(self.rows, &features);
        // Two-valued columns usually select a rule. Compare neighbors with
        // the same selection as well as neighbors across it.
        let binary: Vec<usize> = (0..arity)
            .filter(|&j| {
                self.rows
                    .iter()
                    .map(|r| &r[j])
                    .collect::<BTreeSet<_>>()
                    .len()
                    == 2
            })
            .collect();
        let count = self.rows.len();
        let seeds = count.min(MAX_SEEDS);
        let mut found: Vec<(Formula, Vec<bool>)> = Vec::new();
        for seed in (0..seeds).map(|k| k * count / seeds) {
            let mut near: Vec<usize> = (0..count).collect();
            near.sort_by_cached_key(|&i| {
                self.rows[i]
                    .iter()
                    .zip(&self.rows[seed])
                    .map(|(a, b)| (a - b).abs())
                    .max()
            });
            let selected = |i: &usize| {
                binary
                    .iter()
                    .all(|&j| self.rows[*i][j] == self.rows[seed][j])
            };
            let same: Vec<usize> = near.iter().copied().filter(selected).collect();
            for order in [Some(near), (!binary.is_empty()).then_some(same)]
                .into_iter()
                .flatten()
            {
                let Some(f) = self.local(&matrix, &features, &order) else {
                    continue;
                };
                if found.iter().any(|(g, _)| *g == f) {
                    continue;
                }
                let inliers: Vec<bool> = (0..count).map(|i| self.fits(&f, i)).collect();
                if inliers.iter().filter(|&&x| x).count() > f.terms.len() + 1 {
                    found.push((f, inliers));
                }
            }
        }
        let mut open = vec![true; count];
        let mut planes = Vec::new();
        while open.contains(&true) && planes.len() < MAX_PLANES {
            let gain =
                |inliers: &[bool]| inliers.iter().zip(&open).filter(|&(&a, &b)| a && b).count();
            let Some((k, _)) = found
                .iter()
                .enumerate()
                .map(|(k, (_, inliers))| (k, gain(inliers)))
                .filter(|&(_, n)| n != 0)
                .max_by_key(|&(k, n)| (n, usize::MAX - k))
            else {
                break;
            };
            let (f, inliers) = found.swap_remove(k);
            for (o, x) in open.iter_mut().zip(inliers) {
                *o &= !x;
            }
            planes.push(f);
        }
        let left = (0..count).filter(|&i| open[i]).collect();
        (planes, left)
    }

    fn local(
        &self,
        matrix: &[Vec<BigInt>],
        features: &[super::Monomial],
        order: &[usize],
    ) -> Option<Formula> {
        let near = order.iter().copied().take(4 * features.len() + 8);
        let (rows, columns) = algebra::independent(matrix, near, features.len() + 1);
        let square: Vec<Vec<BigInt>> = rows
            .iter()
            .map(|&i| columns.iter().map(|&j| matrix[i][j].clone()).collect())
            .collect();
        let labels: Vec<BigInt> = rows.iter().map(|&i| self.labels[i].clone()).collect();
        let all: Vec<usize> = (0..rows.len()).collect();
        let (x, d) = compact::interpolate(&square, &labels, &all)?;
        Some(Formula {
            constant: x[0].clone(),
            terms: columns[1..]
                .iter()
                .zip(&x[1..])
                .filter(|(_, c)| !c.is_zero())
                .map(|(&j, c)| (features[j - 1].clone(), c.clone()))
                .collect(),
            divisor: d,
        })
    }

    fn tree(&self, planes: &[Formula]) -> Option<Model> {
        let masks: Vec<Vec<bool>> = (0..self.rows.len())
            .map(|i| planes.iter().map(|p| self.fits(p, i)).collect())
            .collect();
        let directions = directions(self.rows[0].len(), planes);
        let values: Vec<Vec<BigInt>> = directions
            .iter()
            .map(|w| self.rows.iter().map(|x| super::dot(w, x)).collect())
            .collect();
        let all: Vec<usize> = (0..self.rows.len()).collect();
        let mut leaves = 0;
        self.grow(planes, &masks, &directions, &values, all, 0, &mut leaves)
    }

    #[allow(clippy::too_many_arguments)]
    fn grow(
        &self,
        planes: &[Formula],
        masks: &[Vec<bool>],
        directions: &[Vec<BigInt>],
        values: &[Vec<BigInt>],
        rows: Vec<usize>,
        depth: usize,
        leaves: &mut usize,
    ) -> Option<Model> {
        let mut total = vec![0usize; planes.len()];
        for &i in &rows {
            for (n, &fits) in total.iter_mut().zip(&masks[i]) {
                *n += usize::from(fits);
            }
        }
        let whole = (0..planes.len())
            .filter(|&k| total[k] == rows.len())
            .min_by_key(|&k| planes[k].size());
        if let Some(k) = whole {
            *leaves += 1;
            return (*leaves <= MAX_LEAVES).then(|| Model::Leaf(planes[k].clone()));
        }
        if depth == MAX_DEPTH {
            return None;
        }
        // Rows that the most common piece on each side does not explain.
        let impurity = |counts: &[usize], n: usize| n - counts.iter().max().unwrap_or(&0);
        let mut mixed = impurity(&total, rows.len());
        let mut ties: Vec<(usize, usize)> = Vec::new();
        let mut orders = Vec::with_capacity(directions.len());
        for (d, value) in values.iter().enumerate() {
            let mut order = rows.clone();
            order.sort_by(|&a, &b| value[a].cmp(&value[b]).then(a.cmp(&b)));
            let mut left = vec![0usize; planes.len()];
            for k in 0..order.len() - 1 {
                for (n, &fits) in left.iter_mut().zip(&masks[order[k]]) {
                    *n += usize::from(fits);
                }
                if value[order[k]] == value[order[k + 1]] {
                    continue;
                }
                let right: Vec<usize> = total.iter().zip(&left).map(|(t, l)| t - l).collect();
                let n = impurity(&left, k + 1) + impurity(&right, order.len() - k - 1);
                if n < mixed {
                    mixed = n;
                    ties.clear();
                }
                if n == mixed && ties.last().is_none_or(|&(last, _)| last != d) {
                    ties.push((d, k));
                }
            }
            orders.push(order);
        }
        if mixed == impurity(&total, rows.len()) {
            return None;
        }
        let ranked = |side: &[usize]| {
            let mut all: Vec<(usize, usize)> = (0..planes.len())
                .map(|p| (side.iter().filter(|&&i| masks[i][p]).count(), p))
                .filter(|&(n, _)| n != 0)
                .collect();
            all.sort_by_key(|&(n, p)| (usize::MAX - n, p));
            all
        };
        // Each side can still hold several pieces. Any pair that changes
        // places in this direction explains the cut. Prefer such a cut among
        // directions that separate the observations equally well.
        let meets = |&(d, k): &(usize, usize)| {
            let order = &orders[d];
            let (left, right) = (ranked(&order[..=k]), ranked(&order[k + 1..]));
            let (low, high) = (&values[d][order[k]], &values[d][order[k + 1]]);
            left.iter()
                .flat_map(|&(_, p)| right.iter().map(move |&(_, q)| (p, q)))
                .filter(|(p, q)| p != q)
                .find_map(|(p, q)| crossing(&directions[d], low, high, &planes[p], &planes[q]))
                .map(|limit| (d, k, limit))
        };
        let (d, k, limit) = ties.iter().find_map(meets).unwrap_or_else(|| {
            let (d, k) = ties[0];
            let at = |k: usize| &values[d][orders[d][k]];
            (d, k, middle(at(k), at(k + 1)))
        });
        let order = std::mem::take(&mut orders[d]);
        let (below, above) = order.split_at(k + 1);
        let (low, high) = (&values[d][order[k]], &values[d][order[k + 1]]);
        let mut child = |rows: &[usize]| {
            let rows = rows.to_vec();
            self.grow(planes, masks, directions, values, rows, depth + 1, leaves)
        };
        Some(Model::Split {
            cut: Cut {
                weights: directions[d].clone(),
                limit,
                gap: (low.clone(), high.clone()),
            },
            below: Box::new(child(below)?),
            above: Box::new(child(above)?),
        })
    }

    /// The fewest consecutive intervals along a direction that one formula
    /// each can fit. Extending an interval never makes a poor fit good.
    fn segments(&self, w: &[BigInt], degree: u8) -> Option<Model> {
        let features = monomials(w.len(), degree);
        let values: Vec<BigInt> = self.rows.iter().map(|x| super::dot(w, x)).collect();
        let mut order: Vec<usize> = (0..self.rows.len()).collect();
        order.sort_by(|&a, &b| values[a].cmp(&values[b]).then(a.cmp(&b)));
        // Equal values cannot be separated in this direction.
        let mut ends: Vec<usize> = (1..order.len())
            .filter(|&k| values[order[k - 1]] != values[order[k]])
            .collect();
        ends.push(order.len());
        let mut start = 0;
        let mut first = 0;
        let (mut cuts, mut pieces) = (Vec::new(), Vec::new());
        while start < order.len() {
            let fit = |k: usize| {
                let (rows, labels) = self.subset(&order[start..ends[k]]);
                compact::within(&rows, &labels, &features, self.config)
            };
            let mut good = (first, fit(first)?);
            let mut step = features.len() + 1;
            let mut bad = ends.len();
            while good.0 + 1 < bad {
                let next = if bad == ends.len() {
                    (good.0 + step).min(bad - 1)
                } else {
                    good.0.midpoint(bad)
                };
                match fit(next) {
                    Some(f) => good = (next, f),
                    None => bad = next,
                }
                step *= 2;
            }
            if let Some(Model::Leaf(previous)) = pieces.last() {
                let (low, high) = (&values[order[start - 1]], &values[order[start]]);
                cuts.push(Cut {
                    weights: w.to_vec(),
                    limit: crossing(w, low, high, previous, &good.1)
                        .unwrap_or_else(|| middle(low, high)),
                    gap: (low.clone(), high.clone()),
                });
            }
            pieces.push(Model::Leaf(good.1));
            if pieces.len() > MAX_LEAVES {
                return None;
            }
            first = good.0 + 1;
            start = ends[good.0];
        }
        (pieces.len() > 1).then(|| balanced(cuts, pieces))
    }
}

/// One constant per row, cut halfway between neighbors on alternating axes.
pub(super) fn table(
    rows: &[Vec<BigInt>],
    labels: &[BigInt],
    order: &[usize],
) -> Result<Model, String> {
    if order.iter().all(|&i| labels[i] == labels[order[0]]) {
        return Ok(Model::Leaf(Formula::constant(labels[order[0]].clone())));
    }
    let distinct = |j: usize| order.iter().map(|&i| &rows[i][j]).collect::<BTreeSet<_>>();
    let axis = (0..rows[0].len())
        .max_by_key(|&j| (distinct(j).len(), usize::MAX - j))
        .expect("at least one input");
    let values: Vec<BigInt> = distinct(axis).into_iter().cloned().collect();
    if values.len() < 2 {
        return Err("a table model needs distinct inputs".into());
    }
    let k = values.len() / 2;
    let (low, high) = (&values[k - 1], &values[k]);
    let (below, above): (Vec<usize>, Vec<usize>) =
        order.iter().partition(|&&i| rows[i][axis] < *high);
    let mut weights = vec![BigInt::zero(); rows[0].len()];
    weights[axis] = BigInt::one();
    Ok(Model::Split {
        cut: Cut {
            weights,
            limit: middle(low, high),
            gap: (low.clone(), high.clone()),
        },
        below: Box::new(table(rows, labels, &below)?),
        above: Box::new(table(rows, labels, &above)?),
    })
}
