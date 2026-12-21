//! Infer numeric place values from the response to varying one scalar.
//! At scale p, an affine run has F(q*p) - F(0) = q*(F(p) - F(0)).
//! A break at q suggests a new place worth q*p in the original units.

/// Two units have already agreed with the extrapolation. Check nearby
/// multiples, a sampled value rounded down to this scale and the endpoint.
/// Bisection finds the first break for a monotone loss of agreement.
/// Intermittent breaks can be missed, so the caller must replay the fit.
fn breakpoint(
    limit: u64,
    sample: u64,
    mut agrees: impl FnMut(u64) -> Result<bool, String>,
) -> Result<Option<u64>, String> {
    let mut low = 2;
    for mut high in [3, 4, sample, limit] {
        if high <= low || high > limit {
            continue;
        }
        if agrees(high)? {
            low = high;
            continue;
        }
        while high - low > 1 {
            let mid = low + (high - low) / 2;
            if agrees(mid)? {
                low = mid;
            } else {
                high = mid;
            }
        }
        return Ok(Some(high));
    }
    Ok(None)
}

pub(super) fn infer(
    field: usize,
    maximum: u64,
    contexts: &[Vec<u64>],
    query: &mut impl FnMut(&[u64]) -> Result<i128, String>,
) -> Result<Vec<u64>, String> {
    if contexts.is_empty()
        || contexts
            .iter()
            .any(|row| row.get(field).is_none_or(|&x| x > maximum))
    {
        return Err("invalid numeric place contexts".into());
    }

    let mut scales = vec![1];
    let mut origins = vec![None; contexts.len()];
    let mut slopes = Vec::with_capacity(contexts.len());
    let mut probe = Vec::new();
    let mut p = 1;
    'places: while maximum / p >= 2 {
        // Probe the earliest possible break first across contexts. One
        // counterexample suffices. Reuse the origin across all scales.
        slopes.clear();
        for (row, origin) in contexts.iter().zip(&mut origins) {
            probe.clone_from(row);
            let base = match *origin {
                Some(base) => base,
                None => {
                    probe[field] = 0;
                    *origin.insert(query(&probe)?)
                }
            };
            probe[field] = p;
            let step = query(&probe)?.checked_sub(base);
            probe[field] = p * 2;
            let change = query(&probe)?.checked_sub(base);
            if let Some(delta) = step {
                if change.is_some() && delta.checked_mul(2) == change {
                    slopes.push((base, delta));
                    continue;
                }
            }
            p *= 2;
            scales.push(p);
            continue 'places;
        }

        let mut next = None;
        for (row, &(base, delta)) in contexts.iter().zip(&slopes) {
            probe.clone_from(row);
            let limit = next.map_or(maximum / p, |q| q - 1);
            let found = breakpoint(limit, row[field] / p, |q| {
                probe[field] = p * q;
                let observed = query(&probe)?.checked_sub(base);
                Ok(observed.is_some() && observed == delta.checked_mul(i128::from(q)))
            })?;
            if let Some(q) = found {
                next = Some(q);
                if q == 3 {
                    break;
                }
            }
        }
        let Some(radix) = next else { break };
        p *= radix;
        scales.push(p);
    }
    Ok(scales)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_whole_fields_include_the_full_unsigned_domain() {
        let rows = [vec![0, 17], vec![u64::MAX, 23]];
        let mut calls = 0;
        let got = infer(0, u64::MAX, &rows, &mut |x| {
            calls += 1;
            Ok(i128::from(x[1]) - 2 * i128::from(x[0]))
        })
        .unwrap();
        assert_eq!(got, [1]);
        assert!(calls <= 12);
    }

    #[test]
    fn scales_are_contextual_and_can_differ_by_field() {
        let rows = [vec![4, 2, 0], vec![50, 56, 1]];
        let mut query = |x: &[u64]| Ok(i128::from(x[2] * (x[0] % 3) + x[1] % 10));
        assert_eq!(infer(0, 255, &rows, &mut query).unwrap(), [1, 3]);
        assert_eq!(infer(1, 255, &rows, &mut query).unwrap(), [1, 10]);
        assert_eq!(infer(2, 1, &rows, &mut query).unwrap(), [1]);
    }

    #[test]
    fn mixed_radices_and_large_breakpoints() {
        let rows = [vec![17]];
        let mut mixed = |x: &[u64]| Ok(i128::from((x[0] / 3) % 5));
        assert_eq!(infer(0, 255, &rows, &mut mixed).unwrap(), [1, 3, 15]);
        let mut large = |x: &[u64]| Ok(i128::from(x[0] % 1_000_003));
        assert_eq!(
            infer(0, u64::MAX, &rows, &mut large).unwrap(),
            [1, 1_000_003]
        );
    }
}
