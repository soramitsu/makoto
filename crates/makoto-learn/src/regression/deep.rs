//! Construct residual ReLU networks one hidden layer at a time.
//!
//! The first layer projects the input on an axis or a pair of axes.
//! Subsequent projections include the previous rectified activation with
//! a nonzero coefficient. Select the direction and bias by the predicted
//! reduction of least-squares loss after refitting the entire readout.
//! Compare free thresholds with thresholds fixed at zero: the latter
//! preserve equalities when an ordering of coordinates matters.

use super::{dot, Bounds, Fit, Linear, Model, Sample};

const MAX_DEPTH: usize = 4;
type Loss = (u64, u64);

#[derive(Clone, Copy)]
enum Knots {
    Free,
    Zero,
    FirstAt(i64),
}

/// Each position corresponds to a distinct depth from 2 through MAX_DEPTH.
/// An exact fit at a lower depth doesn't acquire redundant layers.
pub(crate) fn path(rows: &[Sample], inputs: &[Bounds], output: Bounds) -> Vec<Option<Model>> {
    let mut best = vec![None; MAX_DEPTH - 1];
    for knots in [Knots::Zero, Knots::Free] {
        fit_chain(rows, output, knots, &mut best);
    }
    if let [b] = inputs {
        // A symmetric function can have little residual correlation with
        // its first fold. Also try a central fold before fitting later knots.
        let mid = b.min + (b.max - b.min + 1) / 2;
        fit_chain(rows, output, Knots::FirstAt(mid), &mut best);
    }
    best.into_iter()
        .map(|entry| entry.map(|(_, model)| model))
        .collect()
}

fn fit_chain(rows: &[Sample], output: Bounds, knots: Knots, best: &mut [Option<(Loss, Model)>]) {
    let Some(mut full) = Fit::new(rows, output) else {
        return;
    };
    let dim = full.dim;
    // Bound the quadratic-in-feature-count direction search. Rows have
    // already been shuffled. Refit the weights on all training rows.
    let probe_count = rows.len().min(8192 / dim);
    let Some(mut probe) = Fit::new(&rows[..probe_count], output) else {
        return;
    };
    let mut layers = Vec::new();
    for depth in 1..=MAX_DEPTH {
        let Some(unit) = choose(&probe, depth - 1, knots) else {
            break;
        };
        let mut data = Vec::with_capacity(rows.len());
        // The largest projection uses two inputs plus twice the previous
        // activation. Including the fitted threshold, the absolute bound
        // grows by at most 4 * (2^32 + previous) at each of four layers.
        for (i, row) in rows.iter().enumerate() {
            let mut value = unit.bias;
            for (w, x) in unit.weights.iter().zip(&row.x) {
                value += w * x;
            }
            if depth > 1 {
                value += unit.weights.last().unwrap() * full.basis.last().unwrap().raw[i];
            }
            data.push(value.max(0));
        }
        let slot = dim + depth - 1;
        if !probe.add_column(data[..probe_count].to_vec(), slot) || !full.add_column(data, slot) {
            break;
        }
        layers.push(vec![unit]);
        if depth < 2 {
            continue;
        }
        let Some((readout, divisor)) = full.readout(slot + 1) else {
            continue;
        };
        // A zero final weight would sever the only path through this layer.
        if readout.weights[slot] == 0 {
            continue;
        }
        let model = Model::Deep {
            layers: layers.clone(),
            readout,
            divisor,
        };
        let Some(loss) = errors(&model, rows, output) else {
            continue;
        };
        let winner = &mut best[depth - 2];
        if winner.as_ref().is_none_or(|(previous, _)| loss < *previous) {
            *winner = Some((loss, model));
        }
        if loss.0 == 0 {
            break;
        }
    }
}

fn errors(model: &Model, rows: &[Sample], output: Bounds) -> Option<Loss> {
    let mut loss = (0u64, 0u64);
    for row in rows {
        let e = model.predict(&row.x, output)?.abs_diff(row.y);
        loss.0 = loss.0.max(e);
        loss.1 += e;
    }
    Some(loss)
}

fn choose(fit: &Fit<'_>, depth: usize, knots: Knots) -> Option<Linear> {
    let loss = dot(&fit.residual, &fit.residual);
    if loss < 1e-10 * fit.train.len() as f64 {
        return None;
    }
    if let (0, Knots::FirstAt(mid)) = (depth, knots) {
        return Some(Linear {
            bias: -mid,
            weights: vec![1],
        });
    }
    let through_zero = matches!(knots, Knots::Zero);
    let previous = if depth == 0 {
        None
    } else {
        Some(&fit.basis.last()?.raw)
    };
    let mut sorted = Vec::with_capacity(fit.train.len());
    let mut highest = loss * 1e-12;
    let mut best = None;
    // For every direction, sweep all distinct knots (including interior
    // optima) or evaluate just the fixed threshold. Opposite directions
    // are redundant since every earlier activation enters the readout.
    let mut consider = |i: usize, a: i64, j: usize, b: i64, h: i64| {
        sorted.clear();
        sorted.extend(fit.train.iter().enumerate().map(|(k, row)| {
            let p = previous.map_or(0, |prev| prev[k]);
            (a * row.x[i] + b * row.x[j] + h * p, k)
        }));
        sorted.sort_unstable();
        if let Some((gain, threshold)) = fit.knot(&sorted, highest, through_zero) {
            highest = gain;
            let mut weights = vec![0; fit.dim + depth];
            weights[i] = a;
            weights[j] += b;
            if depth > 0 {
                weights[fit.dim + depth - 1] = h;
            }
            best = Some(Linear {
                bias: -threshold,
                weights,
            });
        }
    };
    for i in 0..fit.dim {
        if depth == 0 {
            consider(i, 1, i, 0, 0);
            for j in i + 1..fit.dim {
                for b in [-1, 1] {
                    consider(i, 1, j, b, 0);
                }
            }
        } else {
            for a in [-1, 1] {
                consider(i, a, i, 0, 1);
                consider(i, a, i, 0, 2);
                for j in i + 1..fit.dim {
                    for b in [-1, 1] {
                        consider(i, a, j, b, 1);
                    }
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{search, Architecture, Config, Objective};

    const BYTE: Bounds = Bounds { min: 0, max: 255 };

    fn config(architecture: Architecture) -> Config {
        Config {
            architecture,
            objective: Objective::Latency,
            max_error: 0,
        }
    }

    fn extrema(dim: usize, minimum: bool) -> Vec<Sample> {
        let mut state = 42u64;
        (0..1024)
            .map(|_| {
                let x: Vec<_> = (0..dim)
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        (state >> 56) as i64
                    })
                    .collect();
                let y = if minimum {
                    x.iter().min()
                } else {
                    x.iter().max()
                };
                Sample { y: *y.unwrap(), x }
            })
            .collect()
    }

    #[test]
    fn auto_discovers_a_genuine_second_layer_and_generalizes() {
        let rows = extrema(3, false);
        let result = search(&rows, &[BYTE; 3], BYTE, config(Architecture::Auto)).unwrap();
        let chosen = &result.ranked[0];
        assert_eq!(result.trials[chosen.trial].architecture, Architecture::Deep);
        assert!(result
            .trials
            .iter()
            .filter(|t| t.architecture == Architecture::Relu)
            .all(|t| t.rejection.is_some()));
        let Model::Deep {
            layers, readout, ..
        } = &chosen.model
        else {
            panic!("expected deep model")
        };
        assert_eq!(layers.len(), 2);
        assert_ne!(layers[1][0].weights[3], 0);
        assert_ne!(readout.weights[4], 0);
        assert_eq!(
            result,
            search(&rows, &[BYTE; 3], BYTE, config(Architecture::Auto)).unwrap()
        );
        for a in 0..=255 {
            for b in (0..=255).step_by(17) {
                for c in [0, 1, a, b, 64, 127, 128, 254, 255] {
                    assert_eq!(
                        chosen.model.predict(&[a, b, c], BYTE),
                        Some(a.max(b).max(c))
                    );
                }
            }
        }
    }

    #[test]
    fn depth_tracks_the_number_of_nonlinear_comparisons() {
        for (dim, minimum) in [(3, true), (4, false), (5, false)] {
            let bounds = vec![BYTE; dim];
            let result = search(
                &extrema(dim, minimum),
                &bounds,
                BYTE,
                config(Architecture::Deep),
            )
            .unwrap();
            let chosen = &result.ranked[0];
            assert_eq!(result.trials[chosen.trial].capacity, dim - 1);
            let features: Vec<_> = (0..dim).map(|i| format!("x{i}")).collect();
            let code = chosen.model.emit(&features, &bounds, BYTE, "m").unwrap();
            assert_eq!(
                code.statements
                    .matches(if minimum { " <= " } else { " >= " })
                    .count(),
                dim - 1
            );
            assert!(!code.statements.contains("raw"));
        }
    }

    #[test]
    fn adaptive_bias_fits_an_unseen_turn_on_a_folded_coordinate() {
        let wave = |x: i64| ((x - 128).abs() - 51).abs();
        let rows: Vec<_> = (0..=255)
            .step_by(2)
            .map(|x| Sample {
                x: vec![x],
                y: wave(x),
            })
            .collect();
        let result = search(&rows, &[BYTE], BYTE, config(Architecture::Deep)).unwrap();
        let model = &result.ranked[0].model;
        let Model::Deep { layers, .. } = model else {
            panic!("expected deep model")
        };
        assert_eq!(layers[1][0].bias, 77);
        for x in 0..=255 {
            assert_eq!(model.predict(&[x], BYTE), Some(wave(x)));
        }
    }

    #[test]
    fn layers_share_only_preceding_values_and_reject_unsafe_arithmetic() {
        let signed = Bounds {
            min: -128,
            max: 127,
        };
        let x = vec!["x".to_string()];
        let row = |weights: Vec<i64>| Linear { bias: 0, weights };
        let net = |second: Vec<i64>| Model::Deep {
            layers: vec![vec![row(vec![1]), row(vec![-1])], vec![row(second)]],
            readout: row(vec![0, 0, 0, -1]),
            divisor: 3,
        };
        let negative_abs = net(vec![0, 1, 1]);
        let code = negative_abs.emit(&x, &[signed], signed, "unit").unwrap();
        assert!(code.statements.contains("unith0"));
        for i in -128i64..=127 {
            assert_eq!(negative_abs.predict(&[i], signed), Some(-i.abs() / 3));
        }
        let bad_width = net(vec![0, 1, 1, 2]);
        assert!(bad_width.predict(&[0], signed).is_none());
        assert!(bad_width.emit(&x, &[signed], signed, "unit").is_none());
        let overflow = net(vec![0, 1, i64::MAX]);
        assert_eq!(overflow.predict(&[0], signed), Some(0));
        assert!(overflow.predict(&[-2], signed).is_none());
        assert!(overflow.emit(&x, &[signed], signed, "unit").is_none());
    }
}
