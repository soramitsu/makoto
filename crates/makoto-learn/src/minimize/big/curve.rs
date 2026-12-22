//! Exact polynomials through measurements on one line.
//!
//! An integer polynomial has integral divided differences (after a fixed
//! factor for halves, thirds and so on). When distant measurements divide
//! exactly, chance is an unlikely explanation. Such a fit is `recognized`.

use super::Knot;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

// Divided differences of an integer-valued polynomial of degree at most
// MAX_DEGREE become integral when multiplied by MAX_DEGREE factorial.
const MAX_DEGREE: usize = 6;
const FACTORIAL: u32 = 720;

/// `(coefs[0] + coefs[1] u + ...) / den` with `u = t - origin`.
#[derive(Debug)]
pub(super) struct Curve {
    origin: BigInt,
    coefs: Vec<BigInt>,
    den: BigInt,
    pub recognized: bool,
    /// A lower degree already explains at least one further measurement.
    pub verified: bool,
}

fn eval(coefs: &[BigInt], u: &BigInt) -> BigInt {
    coefs
        .iter()
        .rev()
        .fold(BigInt::zero(), |sum, c| sum * u + c)
}

fn derivative(coefs: &[BigInt]) -> Vec<BigInt> {
    let terms = coefs.iter().enumerate().skip(1);
    terms.map(|(k, c)| c * k).collect()
}

/// Nearest integer to `n / d` for a nonzero denominator.
pub(super) fn round(n: &BigInt, d: &BigInt) -> BigInt {
    let (n, d) = if d.is_negative() {
        (-n, -d)
    } else {
        (n.clone(), d.clone())
    };
    let twice: BigInt = n * 2u8 + &d;
    let den: BigInt = d * 2u8;
    let q = &twice / &den;
    if twice < &q * den {
        q - 1u8
    } else {
        q
    }
}

impl Curve {
    /// The parabola through three knots with ascending positions.
    pub fn parabola(left: &Knot, mid: &Knot, right: &Knot) -> Self {
        let (l, r) = (&mid.t - &left.t, &right.t - &mid.t);
        // Work relative to the middle so that a huge common offset cancels.
        let (a, b) = (&left.y - &mid.y, &right.y - &mid.y);
        let linear = &b * &l * &l - &a * &r * &r;
        let square = a * &r + b * &l;
        let den = &l * &r * (&l + &r);
        Self {
            origin: mid.t.clone(),
            coefs: vec![&mid.y * &den, linear, square],
            den,
            recognized: false,
            verified: false,
        }
    }

    /// Interpolate the longest run of knots nearest `b` with integral
    /// divided differences. Return nothing if fewer than three qualify.
    pub fn recognize(knots: &[Knot], b: usize) -> Option<Self> {
        let (mut l, mut r) = (b, b + 1);
        let mut used: Vec<usize> = vec![b];
        // The last diagonal of the divided difference table.
        let mut diagonal = vec![&knots[b].y * FACTORIAL];
        let mut newton = diagonal.clone();
        let mut evidence = 0;
        while used.len() < MAX_DEGREE + 2 && (l > 0 || r < knots.len()) {
            let left = l > 0
                && (r == knots.len() || &knots[b].t - &knots[l - 1].t <= &knots[r].t - &knots[b].t);
            let i = if left { l - 1 } else { r };
            let mut next = &knots[i].y * FACTORIAL;
            let mut row = vec![next.clone()];
            let mut bits = 0;
            let mut exact = true;
            for (k, &j) in used.iter().rev().enumerate() {
                let width = &knots[i].t - &knots[j].t;
                let rise = next - &diagonal[k];
                next = &rise / &width;
                if &next * &width != rise {
                    exact = false;
                    break;
                }
                if k > 0 {
                    bits += width.bits();
                }
                row.push(next.clone());
            }
            if !exact {
                break;
            }
            if left {
                l -= 1;
            } else {
                r += 1;
            }
            used.push(i);
            newton.push(row.last().expect("nonempty row").clone());
            // Two further measurements on the same polynomial suffice.
            if newton.len() > 3 && newton[newton.len() - 2..].iter().all(BigInt::is_zero) {
                evidence = bits;
                break;
            }
            diagonal = row;
            evidence = bits;
        }
        if used.len() < 3 {
            return None;
        }
        let degree = newton.iter().rposition(|c| !c.is_zero()).unwrap_or(0);
        if degree > MAX_DEGREE {
            return None;
        }
        // Expand the Newton form around the best knot.
        let origin = knots[b].t.clone();
        let mut coefs = vec![BigInt::zero(); degree + 1];
        for k in (0..=degree).rev() {
            let root = &knots[used[k]].t - &origin;
            for i in (0..=degree).rev() {
                let carry = if i > 0 {
                    coefs[i - 1].clone()
                } else {
                    BigInt::zero()
                };
                coefs[i] = carry - &coefs[i] * &root;
            }
            coefs[0] += &newton[k];
        }
        Some(Self {
            origin,
            coefs,
            den: FACTORIAL.into(),
            recognized: evidence > 24,
            verified: degree + 2 <= used.len(),
        })
    }

    /// Express the same polynomial relative to another origin.
    pub fn rebase(&mut self, origin: &BigInt) {
        let u = origin - &self.origin;
        let n = self.coefs.len();
        for i in 0..n {
            for k in (i..n - 1).rev() {
                let carry = &self.coefs[k + 1] * &u;
                self.coefs[k] += carry;
            }
        }
        self.origin.clone_from(origin);
    }

    pub fn degree(&self) -> usize {
        self.coefs.len() - 1
    }

    pub fn at(&self, t: &BigInt) -> BigInt {
        round(&eval(&self.coefs, &(t - &self.origin)), &self.den)
    }

    /// An integer near a low critical point, or nothing if the curve has no
    /// minimum below the measurement at its origin.
    pub fn minimizer(&self) -> Option<BigInt> {
        let degree = self.degree();
        if degree == 2 {
            let [_, b, a] = &self.coefs[..] else {
                unreachable!()
            };
            return a
                .is_positive()
                .then(|| &self.origin + round(&-b, &(a * 2u8)));
        }
        if degree < 2 {
            return None;
        }
        let slope = derivative(&self.coefs);
        let bend = derivative(&slope);
        let third = derivative(&bend);
        // The mean of the critical points is exact for a power of a line.
        let mean = round(
            &-&self.coefs[degree - 1],
            &(&self.coefs[degree] * BigInt::from(degree)),
        );
        let mut best: Option<(BigInt, BigInt)> = None;
        for start in [BigInt::zero(), mean] {
            let mut u = start;
            for _ in 0..64 {
                // Newton's method on the ratio of the first two derivatives
                // converges quadratically even at a repeated root.
                let (f, g, h) = (eval(&slope, &u), eval(&bend, &u), eval(&third, &u));
                let den = &g * &g - &f * h;
                if den.is_zero() || f.is_zero() {
                    break;
                }
                let step = round(&(f * g), &den);
                if step.is_zero() {
                    break;
                }
                u -= step;
            }
            for v in [&u - 1u8, &u + 1u8, u] {
                let y = eval(&self.coefs, &v);
                if best.as_ref().is_none_or(|(low, _)| y < *low) {
                    best = Some((y, v));
                }
            }
        }
        let (y, u) = best?;
        // Reject maxima and inflection points.
        (y < self.coefs[0] || (y == self.coefs[0] && u.is_zero() && self.coefs[1].is_zero()))
            .then(|| &self.origin + u)
    }

    /// Slope and curvature at `t`, both times `den`. Curvature is the second
    /// derivative.
    pub fn local(&self, t: &BigInt) -> (BigInt, BigInt, &BigInt) {
        let u = t - &self.origin;
        let slope = derivative(&self.coefs);
        let bend = derivative(&slope);
        (eval(&slope, &u), eval(&bend, &u), &self.den)
    }
}

/// Bits of a relative error. Exact predictions score below any other.
pub(super) fn miss(predicted: &BigInt, actual: &BigInt, spread: &BigInt) -> i64 {
    let off = (predicted - actual).abs();
    if off.is_zero() {
        -(1 << 40)
    } else {
        off.bits() as i64 - spread.max(&BigInt::one()).bits() as i64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn knots(ts: &[BigInt], f: impl Fn(&BigInt) -> BigInt) -> Vec<Knot> {
        let knot = |t: &BigInt| Knot {
            t: t.clone(),
            y: f(t),
        };
        ts.iter().map(knot).collect()
    }

    #[test]
    fn rounding_is_to_the_nearest_integer() {
        for (n, d, want) in [(7, 2, 4), (-7, 2, -3), (7, -2, -3), (-9, 4, -2), (0, -3, 0)] {
            assert_eq!(round(&n.into(), &d.into()), want.into());
        }
    }

    #[test]
    fn integral_differences_identify_polynomials() {
        let c = BigInt::one() << 700u32;
        let ts = [0, 1, -1, 3].map(BigInt::from);
        let mut ts = ts.to_vec();
        ts.push(BigInt::one() << 300u32);
        ts.push(-BigInt::one() << 500u32);
        ts.sort();
        for degree in [2u32, 4] {
            let f = |t: &BigInt| (t - &c).pow(degree) * 5u8 + 3u8;
            let line = knots(&ts, f);
            let b = (0..line.len()).min_by_key(|&i| line[i].y.clone()).unwrap();
            let curve = Curve::recognize(&line, b).unwrap();
            assert!(curve.recognized);
            assert_eq!(curve.degree(), degree as usize);
            assert_eq!(curve.minimizer().unwrap(), c);
            assert_eq!(curve.at(&c), 3.into());
        }
        // A kink leaves remainders.
        let line = knots(&ts, |t| (t - 2u8).abs() * 7u8 + (t % 5u8).abs());
        assert!(!Curve::recognize(&line, 2).is_some_and(|c| c.recognized));
    }
}
