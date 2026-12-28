//! Find changes in a single boolean without learning the number,
//! positions or identities of the comparisons that produced it.
use super::feedback::Trace;
use std::cmp::Ordering;

const ROOT_DEPTH: u32 = 7;
const EDGE: u64 = 64;
const SPARSE_DEPTH: u32 = 3;
const EDGE_DEPTH: u32 = 5;
const SHORT_DEPTH: u32 = ROOT_DEPTH + 3;
const ACTIVE_DEPTH: u32 = 11;
const CELLS: u64 = 1 << ACTIVE_DEPTH;
const LAST_RETRY: u32 = ACTIVE_DEPTH + 1;

// Once all binary cuts agree, sample near the thirds. In each
// eight-cell block, shift one probe towards the nearest outer edge.
// In a group of four blocks, the two end blocks reach a little less
// far on their inward sides. Positions are thirty-seconds of a cell.
fn flat_cuts(cell: u64) -> [u64; 2] {
    match cell % 8 {
        0 => [10, if cell / 8 % 4 == 3 { 29 } else { 30 }],
        7 => [if (cell / 8).is_multiple_of(4) { 3 } else { 2 }, 22],
        _ => [10, 22],
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RootPass {
    Sparse,
    Midpoints(u32),
    Fill,
    Retry(u32),
}

struct Search {
    left: usize,
    extra: usize,
    pass: RootPass,
    refined: bool,
    edge_anchor: bool,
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
    mut visit: impl FnMut(&[u64]) -> Result<Option<(Trace, bool)>, String>,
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
        pass: RootPass::Sparse,
        refined: false,
        edge_anchor: false,
    };
    let mut root_cuts = vec![Vec::new(); widths.len()];
    let mut next = 0;
    while next < anchors.len() {
        let (base, fixed) = anchors[next].clone();
        next += 1;
        let root = fixed == 0;
        search.edge_anchor = base.iter().zip(widths).enumerate().any(|(k, (&x, &w))| {
            fixed & (1 << k) != 0 && w >= 16 && x.min((u64::MAX >> (64 - w)) - x) <= EDGE + 1
        });
        let mut changed = false;
        let mut new_hit = false;
        for (axis, &w) in widths.iter().enumerate() {
            if fixed & (1 << axis) != 0 || (root && search.pass != RootPass::Sparse && w < 16) {
                continue;
            }
            let mut row = base.clone();
            let mut sample = |x| {
                row[axis] = x;
                Ok(visit(&row)?.map(|(trace, wrong)| {
                    new_hit |= wrong;
                    trace
                }))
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
        // A flat bit and a new label discrepancy give the interval
        // checker a starting point. A hit from before this sweep doesn't
        // rule out other guards, so it must not suppress the retries.
        if root && !changed && !new_hit {
            // Advance all flat fields one level at a time up to 32
            // intervals before paying for dense edge checks.
            search.pass = match search.pass {
                RootPass::Sparse => RootPass::Midpoints(SPARSE_DEPTH + 1),
                RootPass::Midpoints(d) if d < EDGE_DEPTH => RootPass::Midpoints(d + 1),
                RootPass::Midpoints(_) => RootPass::Fill,
                RootPass::Fill => RootPass::Retry(ROOT_DEPTH + 1),
                RootPass::Retry(LAST_RETRY) => break,
                RootPass::Retry(d) => RootPass::Retry(d + 1),
            };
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
    let edge = if root { EDGE } else { 2 };
    let depth = if root {
        match search.pass {
            RootPass::Retry(d) => d,
            _ => ROOT_DEPTH,
        }
    } else if single {
        // Probe both sides cheaply. A lone inner change will still
        // refine through the full root grid before the finer cuts.
        3
    } else {
        2
    };
    let retry = root && depth > ROOT_DEPTH;
    let sparse = root && width >= 16;
    let edge_cut = |x: u64| !sparse || x < 2 || x % 16 == 15;
    if !root || search.pass == RootPass::Sparse {
        // Three visible changes leave no room for another pair within
        // the four-point repair limit. Bisect those changes directly.
        let coarse = if sparse { SPARSE_DEPTH } else { depth };
        // Start with a sparse check near both word boundaries.
        let cuts = (0..edge)
            .filter(|&x| edge_cut(x))
            .chain(
                (1..1u64 << coarse)
                    .map(|i| i << (width - coarse))
                    .filter(|&x| x >= edge && x <= max - edge),
            )
            .chain((max - (edge - 1)..=max).filter(|&x| edge_cut(max - x)));
        for x in cuts {
            let Some(t) = sample(x, false)? else {
                return Ok(false);
            };
            if let Some(b) = t.bit() {
                cuts_with_bits.push((x, b));
            }
        }
    }
    // Three changes leave no room for another pair under the four-point
    // repair limit. Check before filling either end and after each level.
    if sparse && !retry && transitions(cuts_with_bits) < 3 {
        let mut add = |cuts_with_bits: &mut Vec<_>, x| {
            let Some(t) = sample(x, false)? else {
                return Ok(false);
            };
            if let Some(b) = t.bit() {
                cuts_with_bits.push((x, b));
            }
            Ok::<_, String>(true)
        };
        // A change wholly within an edge can hide several more.
        let fill = search.pass == RootPass::Fill;
        let active_edge = cuts_with_bits.windows(2).find_map(|ab| {
            (ab[0].1 != ab[1].1 && (ab[1].0 < edge || ab[0].0 > max - edge))
                .then_some(ab[0].0 > max - edge)
        });
        let edge_first = fill || active_edge.is_some();
        let edge_points = |high: bool| {
            (0..edge)
                .filter(|&x| !edge_cut(x))
                .map(move |x| if high { max - x } else { x })
        };
        let start = match search.pass {
            RootPass::Midpoints(d) => d,
            RootPass::Fill => EDGE_DEPTH + 1,
            _ => SPARSE_DEPTH + 1,
        };
        let edge_level = if fill { start } else { EDGE_DEPTH };
        for level in start..=depth {
            let midpoint_pass = search.pass == RootPass::Midpoints(level);
            if !fill && !midpoint_pass && !matches!(transitions(cuts_with_bits), 1 | 2) {
                break;
            }
            for i in (1..1u64 << level).step_by(2) {
                if !add(cuts_with_bits, i << (width - level))? {
                    return Ok(false);
                }
            }
            cuts_with_bits.sort_unstable();
            // Refining to 32 intervals can expose a pair
            // in the interior and save both dense edge scans.
            if level == edge_level && edge_first && (fill || transitions(cuts_with_bits) < 3) {
                // Finish the active edge first. Three visible changes
                // leave no room for a hidden pair at the other end.
                let high = active_edge.unwrap_or(false);
                for upper in [high, !high] {
                    for x in edge_points(upper) {
                        if !add(cuts_with_bits, x)? {
                            return Ok(false);
                        }
                    }
                    cuts_with_bits.sort_unstable();
                    if !fill && transitions(cuts_with_bits) >= 3 {
                        break;
                    }
                }
            }
        }
        if !edge_first
            && transitions(cuts_with_bits) < 3
            && cuts_with_bits
                .windows(2)
                .any(|ab| ab[0].1 != ab[1].1 && (ab[0].0 < edge || ab[1].0 > max - edge))
        {
            for x in edge_points(false).chain(edge_points(true)) {
                if !add(cuts_with_bits, x)? {
                    return Ok(false);
                }
            }
            cuts_with_bits.sort_unstable();
        }
    }
    // Each retry fills one level of the flat grid. Only one active
    // sweep can use the deeper levels, leaving room to bisect and follow
    // any nested comparisons it exposes.
    if !search.refined && width >= 16 {
        // An entirely flat grid can hide two pairs. Charge the last two
        // retries to the optional allowance, keeping the ordinary attempts
        // available to bisect any changes on this or a later field.
        let optional = retry && depth >= ACTIVE_DEPTH;
        if optional {
            let cost = if depth == LAST_RETRY {
                CELLS as usize * flat_cuts(0).len()
            } else {
                CELLS as usize / 2
            };
            if search.extra < cost {
                return Ok(true);
            }
            search.extra -= cost;
        }
        let first = if retry { depth } else { depth + 1 };
        let short = root && !retry && transitions(cuts_with_bits) == 2;
        let target = if short { SHORT_DEPTH } else { ACTIVE_DEPTH };
        for level in first..=depth.max(target) {
            if level != depth {
                let changes = transitions(cuts_with_bits);
                if changes != 2 && !(single && changes == 1) {
                    break;
                }
                search.refined = true;
                if !root && changes == 1 && level > ROOT_DEPTH {
                    if !refine_inner(width, cuts_with_bits, |x| sample(x, false))? {
                        return Ok(false);
                    }
                    break;
                }
            }
            let step = 1u64 << (width - level + 1);
            let sorted = cuts_with_bits.len();
            'level: for i in 0..(1u64 << (level - 1)) {
                let parts = if level == LAST_RETRY {
                    &flat_cuts(i)[..]
                } else {
                    &[16][..]
                };
                for &part in parts {
                    let x = i * step + (step / 32) * part;
                    if x < edge || x > max - edge {
                        continue;
                    }
                    let Some(t) = sample(x, optional)? else {
                        return Ok(false);
                    };
                    if let Some(b) = t.bit() {
                        cuts_with_bits.push((x, b));
                        // Splitting an equal-ended interval exposes two
                        // more changes. Finish the grid on a flat retry,
                        // but stop an active sweep once it finds a pair.
                        if level != depth
                            && bracket(&cuts_with_bits[..sorted], x)
                                .is_some_and(|(_, end)| end != b)
                        {
                            break 'level;
                        }
                    }
                }
            }
            cuts_with_bits.sort_unstable();
        }
        let changes = transitions(cuts_with_bits);
        if root && (search.refined || optional) && (changes == 2 || (single && changes == 1)) {
            search.refined = true;
            if !reveal_pair(
                width,
                edge,
                depth,
                changes == 1,
                search.extra,
                cuts_with_bits,
                &mut sample,
            )? {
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
        // Near a word edge, a nested guard often tests another small
        // distance from either end. Try one split 64 positions from
        // the sampled 1 or max-1. Fall back to the full bracket if
        // this input was cached without a bit.
        if search.edge_anchor && width >= 16 {
            let pivot = if lo < EDGE + 1 {
                EDGE + 1
            } else {
                max - (EDGE + 1)
            };
            if lo < pivot && pivot < hi {
                let Some(t) = sample(pivot, false)? else {
                    return Ok(false);
                };
                if let Some(b) = t.bit() {
                    if b == start {
                        lo = pivot;
                    } else {
                        hi = pivot;
                    }
                }
            }
        }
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

// One visible inner change can hide two more behind the same outer
// guard. Probe around the fifths, then close to a grid line before
// trying the remaining interior cuts. Mirroring on odd cells puts a
// probe on both sides of every other grid line.
fn refine_inner(
    width: u32,
    cuts: &mut Vec<(u64, bool)>,
    mut sample: impl FnMut(u64) -> Result<Option<Trace>, String>,
) -> Result<bool, String> {
    let step = 1u64 << (width - ROOT_DEPTH);
    for (parts, divisor) in [
        (&[6][..], 40),
        (&[8, 16, 24][..], 40),
        (&[25, 23][..], 32),
        (&[1][..], 128),
        (&[4, 12, 19, 28, 36][..], 40),
    ] {
        let sorted = cuts.len();
        'pass: for i in 0..1u64 << ROOT_DEPTH {
            for &part in parts {
                // At the ends of each block, bracket 3/4 with 23/32
                // and 25/32. Reflection brackets 1/4 in odd cells.
                if part == 23 && !matches!(i % 8, 0 | 7) {
                    continue;
                }
                // In two reflected cells per block, move the first
                // fifth to the quarter and nudge the third past 3/5.
                let (part, divisor) = match (i % 8, part, divisor) {
                    (2 | 5, 8, 40) => (1, 4),
                    (2 | 5, 24, 40) => (29, 48),
                    _ => (part, divisor),
                };
                let part = if i % 2 == 0 { part } else { divisor - part };
                let x = i * step + step * part / divisor;
                let Some(t) = sample(x)? else {
                    return Ok(false);
                };
                if let Some(b) = t.bit() {
                    cuts.push((x, b));
                    if bracket(&cuts[..sorted], x).is_some_and(|(_, end)| end != b) {
                        break 'pass;
                    }
                }
            }
        }
        cuts.sort_unstable();
        if transitions(cuts) != 1 {
            break;
        }
    }
    Ok(true)
}

// The sorted prefix contains the current grid, without the cuts being
// tried in this pass. Only equal endpoints can conceal a cancelling pair.
fn bracket(cuts: &[(u64, bool)], x: u64) -> Option<(usize, bool)> {
    let j = cuts.partition_point(|&(v, _)| v < x);
    if j == 0 || j == cuts.len() || cuts[j - 1].1 != cuts[j].1 {
        return None;
    }
    Some((j, cuts[j].1))
}

// A single opposite bit between equal endpoints exposes both transitions.
// Stop there and let ordinary bisection find their exact locations.
fn reveal_pair(
    width: u32,
    edge: u64,
    depth: u32,
    single: bool,
    mut remaining: usize,
    cuts: &mut Vec<(u64, bool)>,
    mut sample: impl FnMut(u64, bool) -> Result<Option<Trace>, String>,
) -> Result<bool, String> {
    let max = u64::MAX >> (64 - width);
    // After an early label hit a lone visible change already had the
    // full 2,048-way sweep. Try one more midpoint in each equal bracket.
    let short = !single && depth == ROOT_DEPTH;
    let cells = if short { 1 << ROOT_DEPTH } else { CELLS };
    let step = 1u64 << (width - cells.ilog2());
    let offsets = if single {
        vec![([1; 8], 2)]
    } else {
        pair_offsets(depth)
    };
    for (pass, &(part, divisor)) in offsets.iter().enumerate() {
        // Keep the final four short cuts optional. Leave the remaining
        // ordinary attempts for bisection and nested comparisons.
        let extra = !short || pass + 4 >= offsets.len();
        // On 64-bit words a root cell spans 2^57 values. Scale the
        // numerator in a wider type before rounding back to a word.
        let offset = part.map(|p| {
            let rounded =
                (u128::from(step) * u128::from(p) + u128::from(divisor / 2)) / u128::from(divisor);
            rounded as u64
        });
        // Cycle through mirrored cuts. This lets the two ends
        // use different spacings without adding a second pass.
        for i in 0..cells {
            if extra && remaining == 0 {
                return Ok(true);
            }
            // An endpoint means this cell has no extra cut on this pass.
            let delta = offset[(i % 8) as usize];
            if delta == 0 || delta == step {
                continue;
            }
            let x = i * step + delta;
            if x < edge || x > max - edge {
                continue;
            }
            let Some((j, end)) = bracket(cuts, x) else {
                continue;
            };
            if extra {
                remaining -= 1;
            }
            let Some(t) = sample(x, extra)? else {
                return Ok(false);
            };
            if t.bit().is_some_and(|b| b != end) {
                cuts.insert(j, (x, !end));
                return Ok(true);
            }
        }
    }
    Ok(true)
}

// Use blocks of eight cells so the two ends can be sampled differently
// while reflecting each lower cut at the other end of the block.
fn pair_offsets(depth: u32) -> Vec<([u64; 8], u64)> {
    let fixed = |p, q| ([p; 8], q);
    let cycle = |[a, b, c, d]: [u64; 4], q| ([a, b, c, d, a, b, c, d], q);
    let alternating = |a, b, q| cycle([a, b, a, b], q);
    let mirror = |(mut parts, q): ([u64; 8], u64)| {
        parts.reverse();
        (parts.map(|p| q - p), q)
    };
    if depth == ROOT_DEPTH {
        // Split each eighth once. Share eight extra cuts across the
        // block, placing them near the ends or near 2/5 and 3/5.
        // Zero and its reflection both stand for a sampled endpoint.
        return [
            ([6, 3, 2, 4, 4, 3, 3, 3], 64),
            ([48, 48, 48, 48, 48, 48, 48, 41], 256),
            ([0, 0, 40, 0, 205, 40, 0, 56], 512),
            cycle([20, 20, 22, 20], 64),
            ([56, 56, 56, 56, 57, 56, 56, 58], 128),
        ]
        .into_iter()
        .flat_map(|cut| [cut, mirror(cut)])
        .collect();
    }
    // After one flat sweep, stagger the cuts near 3/16 and 3/8.
    // After two, trade one in four 3/8 cuts for a rounded third.
    let first_retry = depth == ROOT_DEPTH + 1;
    let [quarter, middle, near, far] = if first_retry {
        // Pair a thirty-second with either 3/28 or a sixteenth
        // in the last two cells of each group of four.
        [
            fixed(31, 128),
            cycle([24, 24, 24, 7], 224),
            cycle([2, 2, 1, 2], 32),
            cycle([25, 25, 22, 25], 128),
        ]
    } else if depth == ROOT_DEPTH + 2 {
        // Vary the first sixteenth by one sixty-fourth at the ends
        // of a four-cell group.
        [
            fixed(1, 4),
            fixed(3, 20),
            cycle([5, 4, 4, 3], 64),
            fixed(3, 16),
        ]
    } else if depth == ACTIVE_DEPTH - 1 {
        // Alternate which side of a block reaches half as far from
        // the endpoint. Even a 16-bit word has 32 steps per fine cell.
        [
            fixed(1, 4),
            fixed(1, 8),
            ([2, 2, 2, 2, 1, 1, 1, 1], 48),
            fixed(5, 24),
        ]
    } else {
        let near = if depth == ACTIVE_DEPTH {
            alternating(1, 2, 24)
        } else {
            fixed(1, 24)
        };
        // The final flat pass sampled near the thirds. Shift one
        // quarter cut in four away from that earlier sample.
        let quarter = if depth == LAST_RETRY {
            cycle([3, 4, 4, 4], 16)
        } else {
            fixed(1, 4)
        };
        [quarter, fixed(1, 8), near, fixed(5, 24)]
    };
    let split = depth.is_multiple_of(2) && depth != LAST_RETRY;
    let center = if split {
        fixed(7, 16)
    } else if depth == ROOT_DEPTH + 2 {
        // Stagger 11/25 and 3/7, on either side of 7/16.
        cycle([75, 75, 77, 75], 175)
    } else {
        fixed(3, 7)
    };
    let inner = match depth - ROOT_DEPTH {
        1 => alternating(47, 50, 128),
        2 => cycle([48, 43, 48, 48], 128),
        // Stagger 5/12 and 2/5 between the cuts at 3/8.
        3 => cycle([50, 45, 48, 45], 120),
        _ => fixed(3, 8),
    };
    let mut parts = vec![
        fixed(1, 2),
        quarter,
        mirror(quarter),
        middle,
        inner,
        mirror(inner),
        mirror(middle),
        near,
        mirror(near),
        center,
        mirror(center),
        far,
        mirror(far),
    ];
    if first_retry {
        parts.extend([fixed(21, 64), fixed(43, 64)]);
    } else if depth == LAST_RETRY {
        // The flat sweep has already sampled near the thirds. Start
        // in the outer eighths and switch sides in adjacent cells.
        parts[0] = alternating(1, 7, 8);
        parts[3] = fixed(1, 2);
        parts[6] = alternating(7, 1, 8);
    } else {
        parts.extend([fixed(2, 7), fixed(5, 7)]);
    }
    parts
}
