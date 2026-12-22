//! Bounded decoders that exchange channels in pairs and attach a clipped
//! position to one of the previous values. The exchange is an involution,
//! so each channel is determined by the first row and the index parity.
//! A stamped channel cannot be fed back into any transition.
use super::{Decoder, Rows};
use std::fmt::Write;

#[derive(Debug, PartialEq, Eq)]
struct Plan {
    // Indices into the initial row at even and odd positions. Add the
    // current row index to the stamped channel after this projection.
    even: Vec<usize>,
    odd: Vec<usize>,
    stamp: usize,
}

fn plan(d: &Decoder) -> Option<Plan> {
    let width = d.length.weights.len();
    if !d.valid(width) {
        return None;
    }
    let channels = d.initial.len();
    let mut stamp = None;
    let mut odd = Vec::with_capacity(channels);
    for (c, h) in d.transition.iter().enumerate() {
        if h.bias != 0 || h.weights[..width].iter().any(|&w| w != 0) {
            return None;
        }
        let row = &h.weights[width..width + channels];
        let source = row.iter().position(|&w| w == 1)?;
        if row.iter().filter(|&&w| w != 0).count() != 1 {
            return None;
        }
        odd.push(source);
        match h.weights[width + channels] {
            0 => {}
            1 if stamp.is_none() => stamp = Some(c),
            _ => return None,
        }
    }
    let stamp = stamp?;
    if odd.contains(&stamp) {
        return None;
    }
    let even = odd.iter().map(|&source| odd[source]).collect::<Vec<_>>();
    for (i, &source) in even.iter().enumerate() {
        if i == stamp {
            // The first row is emitted before the transition. Its stamped
            // value must equal the base of all later even rows at index 0.
            if d.initial[i] != d.initial[source] {
                return None;
            }
        } else if i != source {
            return None;
        }
    }
    Some(Plan { even, odd, stamp })
}

pub(super) fn supported(d: &Decoder) -> bool {
    plan(d).is_some()
}

/// Emit after reserving exactly the byte-length head's predicted count.
/// The ordinary recurrent loop remains the fallback on a failed match.
pub(super) fn emit(
    code: &mut String,
    p: &str,
    rows: Rows,
    context: &[String],
    d: &Decoder,
    initial: &[String],
) -> bool {
    let Some(plan) = plan(d) else {
        return false;
    };
    if context.len() != d.length.weights.len()
        || rows.width != d.initial.len()
        || initial.len() != rows.width
        || !rows.array
    {
        return false;
    }
    let (k, n, out) = (format!("{p}index"), format!("{p}count"), format!("{p}out"));
    let fail = rows.failure();
    let success = rows.success(&out);
    let push = |code: &mut String, order: &[usize], offset: usize| {
        let mut values = order
            .iter()
            .map(|&i| initial[i].clone())
            .collect::<Vec<_>>();
        let src = order[plan.stamp];
        let base = &d.initial[src];
        writeln!(code, "if {out}.len()>={n} {{return {fail};}}").unwrap();
        values[plan.stamp] = if base.bias == 0 && base.weights.iter().all(|&w| w == 0) {
            if offset == 0 {
                format!("{k} as u8")
            } else {
                format!("({k}+1) as u8")
            }
        } else {
            // The position is at most 254. The sum of this and a byte
            // is exactly representable in u16 before saturation.
            let value = format!("{p}sum{offset}");
            let stamp = format!("{p}stamp{offset}");
            writeln!(
                code,
                "let {value}=({} as u16)+({k} as u16)+{offset}u16;
                 let {stamp}=if {value}>255 {{255u8}} else {{{value} as u8}};",
                initial[src]
            )
            .unwrap();
            stamp
        };
        writeln!(code, "vec_push(&mut {out},{});", rows.row(&values)).unwrap();
    };
    writeln!(
        code,
        "let mut {k}:usize=0;
        while {k}+1<{n}
        invariant {k}<={n}
        invariant {n}<=capacity({out})
        invariant {n}<=255
        decreases {n}-{k} {{"
    )
    .unwrap();
    push(code, &plan.even, 0);
    push(code, &plan.odd, 1);
    writeln!(code, "{k}={k}+2; }} if {k}<{n} {{").unwrap();
    push(code, &plan.even, 0);
    writeln!(code, "}} if {out}.len()>255 {{return {fail};}} {success}").unwrap();
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_learn::sequence::Head;

    fn example() -> Decoder {
        let state = |a, b| Head {
            weights: vec![a, b],
            bias: 0,
        };
        let step = |source: usize, pos| {
            let mut weights = vec![0; 6];
            weights[2 + source] = 1;
            weights[5] = pos;
            Head { weights, bias: 0 }
        };
        // Put the stamp in the middle and use two nonconstant bases.
        Decoder {
            length: state(1, 0),
            initial: vec![state(1, 0), state(0, 1), state(0, 1)],
            transition: vec![step(2, 0), step(0, 1), step(0, 0)],
        }
    }

    #[test]
    fn both_phases_preserve_the_previous_value_and_clipping() {
        let d = example();
        let plan = plan(&d).unwrap();
        assert_eq!(
            plan,
            Plan {
                even: vec![0, 2, 2],
                odd: vec![2, 0, 0],
                stamp: 1
            }
        );
        for n in 0..=255u8 {
            for other in [0, 1, 100, 254, 255] {
                let initial = [n, other, other];
                let generated = d.predict_flat(&[n, other]).unwrap();
                assert_eq!(generated.len(), usize::from(n) * 3);
                for (i, row) in generated.chunks_exact(3).enumerate() {
                    let order = if i % 2 == 0 { &plan.even } else { &plan.odd };
                    for (j, &src) in order.iter().enumerate() {
                        let offset = if j == plan.stamp { i as u8 } else { 0 };
                        assert_eq!(row[j], initial[src].saturating_add(offset));
                    }
                }
            }
        }
    }

    #[test]
    fn reject_dependencies_that_break_the_two_phase_projection() {
        let d = example();
        for edit in [
            |d: &mut Decoder| d.transition[0].bias = 1,
            |d: &mut Decoder| d.transition[1].weights[0] = 1,
            |d: &mut Decoder| d.transition[2].weights[5] = 1,
            |d: &mut Decoder| d.transition[1].weights[5] = -1,
            |d: &mut Decoder| d.transition[1].weights[5] = 0,
            |d: &mut Decoder| d.transition[2].weights.swap(2, 3),
            |d: &mut Decoder| d.transition[2].weights.swap(2, 4),
            |d: &mut Decoder| d.transition[1].weights[4] = 1,
            |d: &mut Decoder| d.transition[0].weights[4] = -1,
            |d: &mut Decoder| d.transition[1].weights.swap(2, 3),
            |d: &mut Decoder| d.initial[1].bias = 3,
            |d: &mut Decoder| d.transition[0].weights.clear(),
        ] {
            let mut changed = d.clone();
            edit(&mut changed);
            assert!(!supported(&changed));
        }
    }
}
