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
