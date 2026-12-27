//! Find changes in a single boolean without learning the number,
//! positions or identities of the comparisons that produced it.
use super::feedback::Trace;
use std::cmp::Ordering;

const ROOT_DEPTH: u32 = 7;
const ACTIVE_DEPTH: u32 = 11;
const CELLS: u64 = 1 << ACTIVE_DEPTH;

struct Search {
    left: usize,
    extra: usize,
    root_depth: u32,
    refined: bool,
}

/// Teacher-side reduction. An empty trace produces false. A comparison
/// crossing its equality flips the bit in either operand orientation,
/// provided other comparisons do not change at the same time.
pub fn comparison_bit(orders: &[Ordering]) -> bool {
    orders
        .iter()
        .take(32)
        .fold(false, |b, &o| b ^ (o == Ordering::Less))
}

pub(super) fn probe(
    widths: &[u32],
    limit: usize,
    early_hit: bool,
    mut visit: impl FnMut(&[u64]) -> Result<Option<Trace>, String>,
) -> Result<(), String> {
    if widths.len() > 6 || widths.contains(&1) {
        return Ok(());
    }
    // Use an interior background so the boundary pass is unlikely to
    // have cached this entire sweep without bits.
    let origin: Vec<_> = widths.iter().map(|w| (u64::MAX >> (64 - w)) / 7).collect();
    let mut anchors = vec![(origin, 0u8)];
    // Keep bisection and follow-up probes independent of the optional
    // fine grid. Both allowances come out of the same teacher budget.
    let left = limit.min(4096);
    let mut search = Search {
        left,
        extra: (limit - left).min(30_720),
        root_depth: ROOT_DEPTH,
        refined: false,
    };
    let mut root_cuts = vec![Vec::new(); widths.len()];
    let mut next = 0;
    while next < anchors.len() {
        let (base, fixed) = anchors[next].clone();
        next += 1;
        let root = fixed == 0;
        let mut changed = false;
        for (axis, &w) in widths.iter().enumerate() {
            if fixed & (1 << axis) != 0 || (root && search.root_depth > ROOT_DEPTH && w < 16) {
                continue;
            }
            let mut row = base.clone();
            let mut sample = |x| {
                row[axis] = x;
                visit(&row)
            };
            // A lone transition may gate several further comparisons.
            // If we already saw an exception, resolve its axis first.
            let single = if root { early_hit } else { anchors.len() <= 3 };
            let mut remember = |x| {
                changed = true;
                let mask = fixed | (1 << axis);
                if anchors.len() < 32 && mask.count_ones() < widths.len() as u32 {
                    let mut r = base.clone();
                    r[axis] = x;
                    if !anchors.iter().any(|(a, _)| *a == r) {
                        anchors.push((r, mask));
                    }
                }
            };
            let mut local = Vec::new();
            let cuts = if root {
                &mut root_cuts[axis]
            } else {
                &mut local
            };
            if !sweep(
                w,
                root,
                single,
                &mut search,
                cuts,
                &mut sample,
                &mut remember,
            )? {
                return Ok(());
            }
        }
        // Take one level across all fields before committing to an active
        // field. A pair can stay on the same side of several midpoints.
        if root && !changed && search.root_depth < ACTIVE_DEPTH {
            search.root_depth += 1;
            next = 0;
        }
    }
    Ok(())
}

fn sweep(
    width: u32,
    root: bool,
    single: bool,
    search: &mut Search,
    cuts_with_bits: &mut Vec<(u64, bool)>,
    visit: &mut impl FnMut(u64) -> Result<Option<Trace>, String>,
    remember: &mut impl FnMut(u64),
) -> Result<bool, String> {
    let mut sample = |x, extra: bool| {
        if !extra {
            if search.left == 0 {
                return Ok(None);
            }
            search.left -= 1;
        }
        visit(x)
    };
    let max = u64::MAX >> (64 - width);
    // Opposite ends of the word can agree after an even number of
    // transitions. Check interior cuts and both extremes as well.
    let edge = if root { 64 } else { 2 };
    let depth = if root {
        search.root_depth
    } else if single {
        ROOT_DEPTH
    } else {
        4
    };
    let retry = root && depth > ROOT_DEPTH;
    if !retry {
        let cuts = (0..edge)
            .chain(
                (1..1u64 << depth)
                    .map(|i| i << (width - depth))
                    .filter(|&x| x >= edge && x <= max - edge),
            )
            .chain(max - (edge - 1)..=max);
        for x in cuts {
            let Some(t) = sample(x, false)? else {
                return Ok(false);
            };
            if let Some(b) = t.bit() {
                cuts_with_bits.push((x, b));
            }
        }
    }
    // Every retry fills one level of the flat grid. Only one active
    // sweep can use the deeper levels, leaving room to bisect and follow
    // any nested comparisons it exposes.
    if !search.refined && width >= 16 {
        // An entirely flat grid can hide two pairs. Charge the last
        // retry to the optional allowance, keeping the ordinary attempts
        // available to bisect any changes on this or a later field.
        let last_retry = retry && depth == ACTIVE_DEPTH;
        if last_retry {
            let cost = (CELLS / 2) as usize;
            if search.extra < cost {
                return Ok(true);
            }
            search.extra -= cost;
        }
        let first = if retry { depth } else { depth + 1 };
        for level in first..=ACTIVE_DEPTH {
            if level > depth {
                let changes = transitions(cuts_with_bits);
                if changes != 2 && !(single && changes == 1) {
                    break;
                }
                search.refined = true;
            }
            for i in (1..1u64 << level).step_by(2) {
                let x = i << (width - level);
                if x < edge || x > max - edge {
                    continue;
                }
                let Some(t) = sample(x, last_retry)? else {
                    return Ok(false);
                };
                if let Some(b) = t.bit() {
                    cuts_with_bits.push((x, b));
                }
            }
            cuts_with_bits.sort_unstable();
        }
        if root && (search.refined || last_retry) && transitions(cuts_with_bits) == 2 {
            search.refined = true;
            if !reveal_pair(width, edge, retry, search.extra, cuts_with_bits, |x| {
                sample(x, true)
            })? {
                return Ok(false);
            }
        }
    }
    let mut previous = None;
    for &(x, bit) in cuts_with_bits.iter() {
        let Some((mut lo, start)) = previous.replace((x, bit)) else {
            continue;
        };
        if bit == start {
            continue;
        }
        let mut hi = x;
        'bisect: while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            // A cached training or boundary row has only a label.
            for x in [mid, mid - 1, mid + 1] {
                if x <= lo || x >= hi {
                    continue;
                }
                let Some(t) = sample(x, false)? else {
                    return Ok(false);
                };
                if let Some(b) = t.bit() {
                    if b == start {
                        lo = x;
                    } else {
                        hi = x;
                    }
                    continue 'bisect;
                }
                remember(x);
            }
            break;
        }
        // Equality can lie on either side of the change. Hold each
        // candidate fixed in turn to expose short-circuited guards.
        remember(lo);
        remember(hi);
    }
    Ok(true)
}

fn transitions(cuts: &[(u64, bool)]) -> usize {
    cuts.windows(2).filter(|ab| ab[0].1 != ab[1].1).count()
}

// Two visible changes leave room for one more pair. A single opposite
// bit between equal endpoints exposes both transitions. Stop there and
// let ordinary bisection find their exact locations. The extra probes
// never consume the reserve for bisection or the remaining fields.
fn reveal_pair(
    width: u32,
    edge: u64,
    cancelled: bool,
    mut remaining: usize,
    cuts: &mut Vec<(u64, bool)>,
    mut sample: impl FnMut(u64) -> Result<Option<Trace>, String>,
) -> Result<bool, String> {
    let max = u64::MAX >> (64 - width);
    let step = 1u64 << (width - ACTIVE_DEPTH);
    // When the first pair was itself hidden, keep the midpoint passes
    // through eighths. Interleave sevenths to reach pairs between the
    // dyadic cuts. The two outer gaps are still full eighths, so bisect
    // them as well. Visit wider gaps first across the whole field.
    const PARTS: [(u64, u64); 15] = [
        (1, 2),
        (1, 4),
        (3, 4),
        (1, 8),
        (3, 8),
        (5, 8),
        (7, 8),
        (1, 16),
        (15, 16),
        (3, 7),
        (4, 7),
        (2, 7),
        (5, 7),
        (1, 7),
        (6, 7),
    ];
    let passes = if cancelled { PARTS.len() } else { 1 };
    for (part, divisor) in PARTS.into_iter().take(passes) {
        for i in 0..CELLS {
            if remaining == 0 {
                return Ok(true);
            }
            // Otherwise probe once per cell, symmetrically on the two
            // sides of each midpoint added by the last subdivision.
            let offset = if cancelled {
                // Round to keep 1/7 distinct from 1/8 even when a
                // 16-bit word leaves only 32 values per cell.
                (step * part + divisor / 2) / divisor
            } else if i % 2 == 0 {
                step * 3 / 4
            } else {
                step / 4
            };
            let x = i * step + offset;
            if x < edge || x > max - edge {
                continue;
            }
            let j = cuts.partition_point(|&(v, _)| v < x);
            if j == 0 || j == cuts.len() || cuts[j - 1].1 != cuts[j].1 {
                continue;
            }
            remaining -= 1;
            let Some(t) = sample(x)? else {
                return Ok(false);
            };
            if let Some(b) = t.bit() {
                if b != cuts[j].1 {
                    cuts.insert(j, (x, b));
                    return Ok(true);
                }
            }
        }
    }
    Ok(true)
}
