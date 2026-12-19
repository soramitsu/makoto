//! Signed clipped readouts shared by graph and tree hidden states.
use super::{dot, Vector, MAX_WIDTH};

pub(super) const WEIGHTS: [i32; 5] = [0, 1, -1, 2, -2];

pub(crate) fn readouts(width: usize) -> Vec<Vector> {
    // All 5^width signed combinations, with cheap sparse readouts first.
    let mut out = Vec::new();
    for mut i in 0..5usize.pow(width as u32) {
        let mut w = [0; MAX_WIDTH];
        for x in &mut w[..width] {
            *x = WEIGHTS[i % 5];
            i /= 5;
        }
        out.push(w);
    }
    out.sort_by_key(|w| w.iter().map(|x| x.abs()).sum::<i32>());
    out
}

pub(super) fn cost(weights: &Vector, bias: i32) -> u32 {
    weights.iter().map(|v| v.unsigned_abs()).sum::<u32>() + bias.unsigned_abs()
}

/// Fit one head to corresponding state/target pairs. Candidates must be
/// sorted by increasing L1 norm. Return weights, bias, SSE and max error.
pub(crate) fn fit_head(
    states: &[Vector],
    labels: &[u8],
    candidates: &[Vector],
) -> (Vector, i32, u64, u8) {
    debug_assert_eq!(states.len(), labels.len());
    debug_assert!(!states.is_empty() && !candidates.is_empty());
    let mut best = (u64::MAX, 255, u32::MAX);
    let mut head = [0; MAX_WIDTH];
    let mut bias = 0;
    'next: for w in candidates {
        let weight = cost(w, 0);
        if best.0 == 0 && best.2 <= weight {
            break;
        }
        // Each interior label determines the bias exactly. Endpoints
        // impose one-sided bounds. For inexact models also consider
        // zero and the mean residual over the unsaturated labels.
        let (mut lower, mut upper) = (-255, 255);
        let (mut sum, mut count) = (0i64, 0i64);
        for (x, &y) in states.iter().zip(labels) {
            let residual = i32::from(y) - dot(w, x);
            if y > 0 {
                lower = lower.max(residual);
            }
            if y < 255 {
                upper = upper.min(residual);
            }
            if lower > upper && best.0 == 0 {
                continue 'next;
            }
            if y > 0 && y < 255 {
                sum += i64::from(residual);
                count += 1;
            }
        }
        if lower <= upper {
            let b = 0.clamp(lower, upper);
            let score = (0, 0, weight + b.unsigned_abs());
            if score < best {
                best = score;
                head = *w;
                bias = b;
            }
            continue;
        }
        let offset = if count > 0 {
            (sum / count).clamp(-255, 255) as i32
        } else {
            ((lower + upper) / 2).clamp(-255, 255)
        };
        for b in std::iter::once(offset).chain((offset != 0).then_some(0)) {
            let mut loss = (0u64, 0u8, weight + b.unsigned_abs());
            for (x, &y) in states.iter().zip(labels) {
                let d = ((dot(w, x) + b).clamp(0, 255) as u8).abs_diff(y);
                loss.0 += u64::from(d).pow(2);
                loss.1 = loss.1.max(d);
                if loss.0 > best.0 {
                    break;
                }
            }
            if loss < best {
                best = loss;
                head = *w;
                bias = b;
            }
        }
    }
    (head, bias, best.0, best.1)
}
