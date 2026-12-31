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
