//! Turn an exact rational fit into a short integer formula.
//!
//! A minimax or interpolated coefficient usually has a long denominator even
//! when a simple fraction works. Within the slack left by the error budget,
//! take the rational with the smallest denominator, then choose the constant
//! that minimizes the largest error of the *rounded* prediction.

use super::{algebra, minimax, Config, Formula, Monomial};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// Above this many unknowns, use least squares instead of the simplex method.
const MAX_MINIMAX: usize = 12;

/// A rational linear model of the feature columns after a constant column.
struct Rational {
    coefficients: Vec<BigInt>,
    divisor: BigInt,
    /// Achieved or provably unavoidable largest residual over `divisor`.
    level: BigInt,
}

/// The constant comes first, so that it survives when the observations cannot
/// tell it from another column. Lower degrees come before higher ones.
pub(super) fn matrix(rows: &[Vec<BigInt>], features: &[Monomial]) -> Vec<Vec<BigInt>> {
    rows.iter()
        .map(|x| {
            std::iter::once(BigInt::one())
                .chain(features.iter().map(|p| super::power(p, x)))
                .collect()
        })
        .collect()
}

/// Small rows first keep the determinants short.
fn by_size(rows: &[Vec<BigInt>]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..rows.len()).collect();
    order.sort_by_cached_key(|&i| (rows[i].iter().map(BigInt::bits).sum::<u64>(), i));
    order
}

/// Interpolate independent observations. The coefficients share one divisor.
pub(super) fn interpolate(
    matrix: &[Vec<BigInt>],
    labels: &[BigInt],
    independent: &[usize],
) -> Option<(Vec<BigInt>, BigInt)> {
    let a = independent.iter().map(|&i| matrix[i].clone()).collect();
    let b = independent
        .iter()
        .map(|&i| vec![labels[i].clone()])
        .collect();
    let (x, d) = algebra::solve(a, b)?;
    let x: Vec<BigInt> = x.into_iter().flatten().collect();
    let g = x.iter().fold(d.clone(), |g, x| algebra::gcd(&g, x));
    Some((x.iter().map(|x| x / &g).collect(), d / g))
}

fn exact(matrix: &[Vec<BigInt>], labels: &[BigInt], x: &[BigInt], d: &BigInt) -> bool {
    matrix
        .iter()
        .zip(labels)
        .all(|(row, y)| super::dot(x, row) == y * d)
}

/// The constant term minimizing the largest rounded error, and that error.
/// Slopes include a zero in the constant column.
fn center(
    matrix: &[Vec<BigInt>],
    labels: &[BigInt],
    slopes: &[BigInt],
    divisor: &BigInt,
) -> (BigInt, BigInt) {
    let sums: Vec<BigInt> = matrix.iter().map(|row| super::dot(slopes, row)).collect();
    let residuals: Vec<BigInt> = sums
        .iter()
        .zip(labels)
        .map(|(s, y)| y * divisor - s)
        .collect();
    let low = residuals.iter().min().expect("nonempty observations");
    let high = residuals.iter().max().expect("nonempty observations");
    // Rounding toward zero moves a quotient by less than one. The optimum is
    // within one of half the spread of the unrounded residuals.
    let mut error = (algebra::floor(&(high - low), &(divisor * 2)) - 1u8).max(BigInt::zero());
    loop {
        let (mut first, mut last): (Option<BigInt>, Option<BigInt>) = (None, None);
        for (s, y) in sums.iter().zip(labels) {
            let (l, u) = (y - &error, y + &error);
            // Dividends whose truncated quotient lies in l..=u.
            let a = if l.is_positive() {
                l * divisor
            } else {
                (l - 1u8) * divisor + 1u8
            } - s;
            let b = if u.is_negative() {
                u * divisor
            } else {
                (u + 1u8) * divisor - 1u8
            } - s;
            if first.as_ref().is_none_or(|x| a > *x) {
                first = Some(a);
            }
            if last.as_ref().is_none_or(|x| b < *x) {
                last = Some(b);
            }
        }
        let (a, b) = first.zip(last).expect("nonempty observations");
        if a > b {
            error += 1u8;
            continue;
        }
        if !a.is_positive() && !b.is_negative() {
            return (BigInt::zero(), error);
        }
        let middle = algebra::floor(&(&a + &b), &2.into());
        // A multiple of the divisor is an integer offset after division.
        let whole = algebra::nearest(&middle, divisor) * divisor;
        let constant = if a <= whole && whole <= b {
            whole
        } else {
            middle
        };
        return (constant, error);
    }
}

fn formula(features: &[Monomial], x: Vec<BigInt>, divisor: BigInt) -> Formula {
    let g = x.iter().fold(divisor.clone(), |g, x| algebra::gcd(&g, x));
    let mut x = x.into_iter().map(|x| x / &g);
    let constant = x.next().expect("constant column");
    Formula {
        terms: features
            .iter()
            .cloned()
            .zip(x)
            .filter(|(_, c)| !c.is_zero())
            .collect(),
        constant,
        divisor: divisor / &g,
    }
}

fn centered(
    matrix: &[Vec<BigInt>],
    labels: &[BigInt],
    features: &[Monomial],
    mut x: Vec<BigInt>,
    divisor: BigInt,
) -> Formula {
    x[0] = BigInt::zero();
    let g = x.iter().fold(divisor.clone(), |g, x| algebra::gcd(&g, x));
    for x in &mut x {
        *x = &*x / &g;
    }
    let divisor = divisor / g;
    x[0] = center(matrix, labels, &x, &divisor).0;
    formula(features, x, divisor)
}

/// Fit the features plus a constant. Every result needs an exact score.
///
/// With `approximate`, search for a formula with a nonzero error when no
/// coefficients interpolate every observation. With `strict`, give up as soon
/// as the budget is provably out of reach.
pub(super) fn fit(
    rows: &[Vec<BigInt>],
    labels: &[BigInt],
    features: &[Monomial],
    config: &Config,
    approximate: bool,
    strict: bool,
) -> Vec<Formula> {
    let full = matrix(rows, features);
    let (independent, columns) = algebra::independent(&full, by_size(rows), features.len() + 1);
    // Drop columns that the observations cannot distinguish from the others.
    let reduced: Vec<Vec<BigInt>>;
    let matrix = if columns.len() == features.len() + 1 {
        &full
    } else {
        reduced = full
            .iter()
            .map(|row| columns.iter().map(|&j| row[j].clone()).collect())
            .collect();
        &reduced
    };
    let features: Vec<Monomial> = columns[1..]
        .iter()
        .map(|&j| features[j - 1].clone())
        .collect();
    let mut results: Vec<Formula> = Vec::new();
    let Some((x, d)) = interpolate(matrix, labels, &independent) else {
        return results;
    };
    let base = if exact(matrix, labels, &x, &d) {
        results.push(formula(&features, x.clone(), d.clone()));
        // Nothing within a zero budget can improve on the exact answer.
        if config.max_error.is_zero() || config.accurate {
            return results;
        }
        Rational {
            coefficients: x,
            divisor: d,
            level: BigInt::zero(),
        }
    } else if !approximate {
        return results;
    } else if independent.len() <= MAX_MINIMAX {
        let Some(m) = minimax::fit(matrix, labels, &independent) else {
            return results;
        };
        // Truncation can absorb a residual below one, never more.
        if strict && m.level >= (&config.max_error + 1u8) * &m.divisor {
            return results;
        }
        Rational {
            coefficients: m.coefficients,
            divisor: m.divisor,
            level: m.level,
        }
    } else {
        let Some((x, d)) = algebra::least_squares(matrix, labels) else {
            return results;
        };
        let worst = matrix
            .iter()
            .zip(labels)
            .map(|(row, y)| (y * &d - super::dot(&x, row)).abs())
            .max()
            .unwrap_or_default();
        Rational {
            coefficients: x,
            divisor: d,
            level: worst,
        }
    };
    let slopes = &base.coefficients[1..];
    let largest: Vec<BigInt> = (1..=slopes.len())
        .map(|j| matrix.iter().map(|r| r[j].abs()).max().unwrap_or_default())
        .collect();
    // Slack is `budget + 1/2 - level`, all over twice the divisor. When the
    // budget is unreachable aim for the nearest reachable error instead.
    let two = &base.divisor * 2;
    let level = &base.level * 2;
    let needed = algebra::ceil(&(&level - &base.divisor), &two).max(BigInt::zero());
    let mut goals = vec![config.max_error.clone().max(needed.clone())];
    if config.accurate {
        goals.push(needed);
        goals.dedup();
    }
    let mut push = |f: Formula| {
        if !results.contains(&f) {
            results.push(f);
        }
    };
    for goal in goals {
        let slack: BigInt = &goal * &two + &base.divisor - &level;
        let slack = slack.max(BigInt::one());
        for (up, down) in [(16u32, 1u32), (4, 1), (1, 1), (1, 4), (1, 64), (1, 4096)] {
            let mut divisor = BigInt::one();
            let mut simple = Vec::with_capacity(slopes.len());
            for (a, max) in slopes.iter().zip(&largest) {
                // The slack is shared equally and spent at the largest input.
                let scale = max * down * slopes.len();
                let (n, d) = (a * 2 * &scale, &scale * &two);
                let t = &slack * up;
                let (p, q) = algebra::simplest((&n - &t, d.clone()), (n + t, d));
                divisor = algebra::lcm(&divisor, &q);
                simple.push((p, q));
            }
            let x = std::iter::once(BigInt::zero())
                .chain(simple.into_iter().map(|(p, q)| p * (&divisor / q)))
                .collect();
            push(centered(matrix, labels, &features, x, divisor));
        }
        // A binary denominator avoids a long common multiple when several
        // unrelated coefficients need precision.
        let reach = largest.iter().max().cloned().unwrap_or_default() * slopes.len() * &two;
        let divisor = BigInt::one() << ((reach / &slack).bits() + 1);
        let x = std::iter::once(BigInt::zero())
            .chain(
                slopes
                    .iter()
                    .map(|a| algebra::nearest(&(a * &divisor), &base.divisor)),
            )
            .collect();
        push(centered(matrix, labels, &features, x, divisor));
    }
    push(centered(
        matrix,
        labels,
        &features,
        base.coefficients,
        base.divisor,
    ));
    results
}

/// The shortest formula within the budget on a subset, if there is one.
pub(super) fn within(
    rows: &[Vec<BigInt>],
    labels: &[BigInt],
    features: &[Monomial],
    config: &Config,
) -> Option<Formula> {
    let low = labels.iter().min()?;
    let high = labels.iter().max()?;
    if high - low <= &config.max_error * 2 {
        return Some(Formula::constant(low + (high - low) / 2u8));
    }
    fit(rows, labels, features, config, true, true)
        .into_iter()
        .filter(|f| explains(f, rows, labels, config))
        .min_by_key(Formula::size)
}

pub(super) fn explains(
    f: &Formula,
    rows: &[Vec<BigInt>],
    labels: &[BigInt],
    config: &Config,
) -> bool {
    rows.iter()
        .zip(labels)
        .all(|(x, y)| (config.range.clamp(f.predict(x)) - y).abs() <= config.max_error)
}
