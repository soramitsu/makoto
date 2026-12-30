//! Find changes in a single boolean without learning the number,
//! positions or identities of the comparisons that produced it.
use super::feedback::Trace;
use std::cmp::Ordering;

const ROOT_DEPTH: u32 = 7;
const EDGE: u64 = 64;
const SPARSE_DEPTH: u32 = 3;
const EDGE_DEPTH: u32 = 5;
const SHORT_DEPTH: u32 = ROOT_DEPTH + 2;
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
        // Normally take the midpoint of 3/4 and 13/16. In the
        // last block of eight, probe closer to 2/3 instead. The
        // first block reflects that choice just above 1/3.
        1 => [10, if cell / 8 % 8 == 7 { 21 } else { 25 }],
        6 => [if (cell / 8).is_multiple_of(8) { 11 } else { 7 }, 22],
        _ => [10, 22],
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RootPass {
    Sparse,
    Midpoints(u32),
    Fill,
    Retry(u32),
    Deferred(usize, u64, u64),
}

struct Search {
    left: usize,
    extra: usize,
    pass: RootPass,
    refined: bool,
    edge_anchor: bool,
    four_guards: bool,
    // At most one outer field can wait while its inner guards are probed.
    can_defer: bool,
    deferred: Option<RootPass>,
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
        four_guards: false,
        can_defer: !early_hit && widths.len() == 2 && left == 4096,
        deferred: None,
    };
    let mut root_cuts = vec![Vec::new(); widths.len()];
    let mut resume: Option<(usize, Vec<_>)> = None;
    // The callback reports only new label disagreements. A cached
    // row must never count twice towards the four-point repair limit.
    let mut hits = 0;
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
            if root && matches!(search.pass, RootPass::Deferred(k, ..) if k != axis) {
                continue;
            }
            if fixed & (1 << axis) != 0 || (root && search.pass != RootPass::Sparse && w < 16) {
                continue;
            }
            let mut row = base.clone();
            let mut sample = |x| {
                row[axis] = x;
                Ok(visit(&row)?.map(|(trace, wrong)| {
                    new_hit |= wrong;
                    hits += usize::from(wrong);
                    trace
                }))
            };
            // A lone transition may gate several further comparisons.
            // If we already saw an exception, resolve its axis first.
            // A resumed guard and the extra root pass each added
            // a queue entry, neither of which is a new guard.
            let saved = resume.take_if(|(index, _)| *index == next);
            let single = if root {
                early_hit
            } else {
                anchors.len() <= if saved.is_some() { 5 } else { 3 }
            };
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
            let mut local = saved.map(|(_, cuts)| cuts).unwrap_or_default();
            let cuts = if root {
                &mut root_cuts[axis]
            } else {
                &mut local
            };
            if !sweep(
                w,
                root.then_some(axis),
                single,
                &mut search,
                cuts,
                &mut sample,
                &mut remember,
            )? {
                return Ok(());
            }
            if !root && single && transitions(cuts) == 1 {
                // A lone inner change could be the only point on this
                // guard. Look for a second outer pair before paying for
                // inner refinement, reusing the cuts on resumption.
                if let Some(pass) = search.deferred.take() {
                    search.pass = pass;
                    anchors.push(anchors[0].clone());
                    anchors.push(anchors[next - 1].clone());
                    resume = Some((anchors.len(), std::mem::take(cuts)));
                }
            }
            // A retry already checked every field at the previous
            // resolution. Once four changes are visible, follow
            // their guards and skip further retries on flat fields.
            if root && matches!(search.pass, RootPass::Retry(_)) && transitions(cuts) >= 4 {
                break;
            }
        }
        if root && changed && widths.len() == 2 {
            // Only use the endpoint shortcut when all four changes
            // are on one axis and the other axis stayed flat.
            let counts = [transitions(&root_cuts[0]), transitions(&root_cuts[1])];
            search.four_guards = matches!(counts, [4, 0] | [0, 4]);
        }
        if next == anchors.len() && hits < 3 {
            // If the inner guards did not expose three disagreements,
            // the outer grid can still hide a pair. Finish that grid.
            if let Some(pass) = search.deferred.take() {
                search.pass = pass;
                anchors.push(anchors[0].clone());
            }
        }
        // Take one level across all fields before committing to an active
        // field. A pair can stay on the same side of several midpoints.
        // A flat bit and a new label discrepancy give the interval
        // checker a starting point. A hit from before this sweep doesn't
        // rule out other guards, so it must not suppress the retries.
        if next == anchors.len() && root && !changed && !new_hit {
            // Advance all flat fields one level at a time up to 32
            // intervals before paying for dense edge checks.
            search.pass = match search.pass {
                RootPass::Sparse => RootPass::Midpoints(SPARSE_DEPTH + 1),
                RootPass::Midpoints(d) if d < EDGE_DEPTH => RootPass::Midpoints(d + 1),
                RootPass::Midpoints(_) => RootPass::Fill,
                RootPass::Fill => RootPass::Retry(ROOT_DEPTH + 1),
                RootPass::Retry(LAST_RETRY) | RootPass::Deferred(..) => break,
                RootPass::Retry(d) => RootPass::Retry(d + 1),
            };
            next = 0;
        }
    }
    Ok(())
}

fn sweep(
    width: u32,
    root_axis: Option<usize>,
    single: bool,
    search: &mut Search,
    cuts_with_bits: &mut Vec<(u64, bool)>,
    visit: &mut impl FnMut(u64) -> Result<Option<Trace>, String>,
    remember: &mut impl FnMut(u64),
) -> Result<bool, String> {
    let root = root_axis.is_some();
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
    // Opposite ends can agree after an even number of transitions.
    // Normally sample the interior as well as both extremes.
    let (edge, depth) = if root {
        let depth = match search.pass {
            RootPass::Retry(d) => d,
            _ => ROOT_DEPTH,
        };
        (EDGE, depth)
    } else if single {
        // Probe both sides cheaply. A lone inner change will still
        // refine through the full root grid before the finer cuts.
        (2, 3)
    } else if search.four_guards && width >= 16 && !search.edge_anchor {
        // With four outer changes, budget for one point per guard.
        // Opposite endpoint bits suffice to start bisection. Keep
        // the denser checks near word boundaries.
        (1, 0)
    } else {
        (2, 2)
    };
    let retry = root && depth > ROOT_DEPTH;
    let sparse = root && width >= 16;
    let edge_cut = |x: u64| !sparse || x < 2 || x == edge - 1;
    if (!root && cuts_with_bits.is_empty()) || (root && search.pass == RootPass::Sparse) {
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
            } else if depth == 0 {
                // A cached endpoint may have a label but no bit.
                let Some(t) = sample(x ^ 1, false)? else {
                    return Ok(false);
                };
                if let Some(b) = t.bit() {
                    cuts_with_bits.push((x ^ 1, b));
                }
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
        // Subdivide a changing edge before committing to a dense
        // scan. Other edges defer these three probes to the fill.
        if let Some(high) = active_edge {
            for x in [15, 31, 47] {
                if !add(cuts_with_bits, if high { max - x } else { x })? {
                    return Ok(false);
                }
            }
            cuts_with_bits.sort_unstable();
        }
        let edge_points = |high: bool| {
            (0..edge)
                .filter(move |&x| !edge_cut(x) && (active_edge != Some(high) || x % 16 != 15))
                .map(move |x| if high { max - x } else { x })
        };
        let start = match search.pass {
            RootPass::Midpoints(d) => d,
            RootPass::Fill | RootPass::Deferred(..) => EDGE_DEPTH + 1,
            _ => SPARSE_DEPTH + 1,
        };
        let edge_level = if fill { start } else { EDGE_DEPTH };
        for level in start..=depth {
            let midpoint_pass = search.pass == RootPass::Midpoints(level);
            let changes = transitions(cuts_with_bits);
            if !fill && !midpoint_pass && !matches!(changes, 1 | 2) {
                break;
            }
            // With one changing interior interval, finish its grid
            // first. It might guard several different inner points.
            if level == EDGE_DEPTH + 1
                && search.can_defer
                && search.pass == RootPass::Sparse
                && changes == 1
            {
                let step = 1 << (width - EDGE_DEPTH);
                if let Some(lo) = cuts_with_bits.windows(2).find_map(|ab| {
                    (ab[0].1 != ab[1].1 && ab[1].0 - ab[0].0 == step).then_some(ab[0].0)
                }) {
                    for i in 1..4 {
                        if !add(cuts_with_bits, lo + i * (step / 4))? {
                            return Ok(false);
                        }
                    }
                    cuts_with_bits.sort_unstable();
                    if let Some(axis) = root_axis.filter(|_| transitions(cuts_with_bits) == 1) {
                        search.deferred = Some(RootPass::Deferred(axis, lo, lo + step));
                        search.can_defer = false;
                    }
                    break;
                }
            }
            let sorted = cuts_with_bits.len();
            for i in (1..1u64 << level).step_by(2) {
                let x = i << (width - level);
                if matches!(search.pass, RootPass::Deferred(_, lo, hi) if lo < x && x < hi) {
                    continue;
                }
                let next = cuts_with_bits.len();
                if !add(cuts_with_bits, x)? {
                    return Ok(false);
                }
                // A cached label contributes no cut. Otherwise, a
                // hidden pair plus any earlier change makes at least
                // three, just as at the end of a full midpoint pass.
                if let Some(&(_, b)) = cuts_with_bits.get(next) {
                    if changes > 0
                        && bracket(&cuts_with_bits[..sorted], x).is_some_and(|(_, end)| end != b)
                    {
                        break;
                    }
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
    if !root && search.deferred.is_some() && single && transitions(cuts_with_bits) == 1 {
        return Ok(true);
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
            let mut revealed = None;
            'level: for i in 0..(1u64 << (level - 1)) {
                let parts = if level == LAST_RETRY {
                    &flat_cuts(i)[..]
                } else if short && level == SHORT_DEPTH {
                    // Move a quarter cut 1/32 towards the center in
                    // cells 1, 7 and 9 of sixteen, counting from zero.
                    // The opposite cells reflect these cuts. Each
                    // cell here consists of two half-steps.
                    match i % 32 {
                        // In cells 2 and 4 the landmarks bracketing
                        // 3/4 are already within 1/8 of one another.
                        // Skip that quarter and its reflection.
                        5 | 9 | 22 | 26 => continue,
                        2 | 14 | 18 => &[18][..],
                        13 | 17 | 29 => &[14][..],
                        _ => &[16][..],
                    }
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
                        // Each equal-ended interval with an opposite
                        // bit inside reveals at least two changes. On a
                        // flat retry we need two distinct intervals. Both
                        // cuts of the last retry can share a bracket.
                        let Some((gap, end)) = bracket(&cuts_with_bits[..sorted], x) else {
                            continue;
                        };
                        if end != b {
                            if level != depth || revealed.is_some_and(|prev| prev != gap) {
                                break 'level;
                            }
                            revealed = Some(gap);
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
        if root && matches!(search.pass, RootPass::Deferred(_, a, b) if lo >= a && hi <= b) {
            continue;
        }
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
// guard. Try the inner three-fifths cut first across the whole grid,
// then the remaining fifths and nearby cuts. Mirroring on odd cells
// covers the opposite side in alternate cells.
fn refine_inner(
    width: u32,
    cuts: &mut Vec<(u64, bool)>,
    mut sample: impl FnMut(u64) -> Result<Option<Trace>, String>,
) -> Result<bool, String> {
    let step = 1u64 << (width - ROOT_DEPTH);
    for (parts, divisor) in [
        (&[24u128][..], 40u128),
        (&[8][..], 40),
        (&[6][..], 40),
        (&[16][..], 40),
        (&[25, 23][..], 32),
        (&[1][..], 128),
        (&[4, 12, 19, 28, 36][..], 40),
    ] {
        let sorted = cuts.len();
        'pass: for i in 0..1u64 << ROOT_DEPTH {
            // Reflect the staggered cuts near fifths, quarters
            // and the edge at opposite ends of each block.
            let lane = (i % 8).min(7 - i % 8);
            // In the four central cells, stagger the cuts near
            // sixths and thirds. Save the midpoint for the two
            // end cells, which need a different central probe.
            let middle = (6..=9).contains(&(i % 16));
            for &part in parts {
                let (part, divisor) = match (lane, part, divisor) {
                    (0, 6, 40) if middle => (11, 64),
                    (0, 12, 40) if middle => (5, 18),
                    // In the central pair keep 23/32 and move the
                    // nearby 7/10 cut a sixtieth past one fifth.
                    (0, 28, 40) if middle => (13, 60),
                    (0, 19, 40) if !middle => (1, 2),
                    (1, 6, 40) if middle => (1, 3),
                    (0, 4, 40) => (2, 3),
                    (0, 24, 40) => (7, 12),
                    (0, 36, 40) => (7, 8),
                    (1, 12, 40) => (1, 16),
                    (1, 19, 40) => (31, 64),
                    (1, 36, 40) => (5, 6),
                    (1, 1, 128) => (63, 64),
                    (2, 1, 128) => (9, 16),
                    (2, 8, 40) => (1, 4),
                    (2, 24, 40) => (29, 48),
                    (2, 28, 40) => (3, 4),
                    // One extra cut per eight cells. Alternate a
                    // neighbor of 2/5 with an outer sixteenth,
                    // then reflect both across the 32-cell block.
                    (2, 36, 40) => match i % 32 {
                        5 | 26 => (25, 64),
                        13 | 18 => (15, 16),
                        _ => continue,
                    },
                    (3, 8, 40) => (6, 25),
                    // In the two middle cells, probe opposite sides
                    // of the midpoint at a distance of 1/24.
                    (3, 19, 40) => (11, 24),
                    (3, 23, 32) => (205, 256),
                    (1 | 2, 23, 32) | (2, 12, 40) => continue,
                    _ => (part, divisor),
                };
                let part = if i % 2 == 0 { part } else { divisor - part };
                // The 205/256 cut can overflow a 64-bit product.
                let x = i * step + (u128::from(step) * part / divisor) as u64;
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
            return Ok(true);
        }
    }
    // In the middle two cells, split the gap next to the
    // three-tenths cut if its endpoints still agree.
    let sorted = cuts.len();
    for i in (0..1u64 << ROOT_DEPTH).filter(|i| matches!(i % 8, 3 | 4)) {
        let Some(x) = split_third(&cuts[..sorted], i * step, step, i % 2 != 0) else {
            continue;
        };
        let Some(t) = sample(x)? else {
            return Ok(false);
        };
        if let Some(bit) = t.bit() {
            cuts.push((x, bit));
            if bracket(&cuts[..sorted], x).is_some_and(|(_, b)| b != bit) {
                break;
            }
        }
    }
    cuts.sort_unstable();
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

// Refine the equal-ended bracket crossing a third of this cell. Bias
// the split towards the nearer cell boundary, reflecting the upper
// half. A cached landmark can widen a bracket beyond the cell.
fn split_third(cuts: &[(u64, bool)], start: u64, step: u64, high: bool) -> Option<u64> {
    let target = start + if high { step - step / 3 } else { step / 3 };
    let (j, _) = bracket(cuts, target)?;
    let (lo, hi) = (cuts[j - 1].0, cuts[j].0);
    if lo < start || hi - start > step {
        return None;
    }
    // Even at width 64 the checked span is at most 2^57.
    let shift = ((hi - lo) * 3 + 4) / 8;
    let x = if high { hi - shift } else { lo + shift };
    (lo < x && x < hi).then_some(x)
}

// After two changes, a flat interval can still hide a pair. Seed the
// quarters with staggered cuts, then split the widest actual gaps.
// Keep the same-bit replies too, so bisection reuses their work.
fn subdivide(
    width: u32,
    cuts: &mut Vec<(u64, bool)>,
    extra: usize,
    mut sample: impl FnMut(u64, bool) -> Result<Option<Trace>, String>,
) -> Result<bool, String> {
    let step = 1u64 << (width - ROOT_DEPTH);
    let max = u64::MAX >> (64 - width);
    // The groups of eight cells run 0, 1, 2, 3, 3, 2, 1, 0.
    let group = |cell: u64| (cell % 64).min(63 - cell % 64) as usize / 8;
    // Positions in 512ths of a cell. Reflect the eight entries
    // across each block of sixteen. The 28 fixed cuts per half
    // block account for 448 ordinary probes over the whole grid.
    const ANCHORS: [(&[u64], &[u64]); 8] = [
        (&[352, 168, 430], &[456, 96, 24]),
        (&[64, 448], &[336, 224, 304]),
        (&[192, 410, 348, 112, 476, 52], &[16, 240, 488]),
        (&[102, 32, 478], &[196, 24, 284]),
        (&[410, 96, 352, 205], &[32, 304, 480]),
        (&[448, 320, 176], &[160, 420, 24]),
        (&[448, 64, 307, 180], &[288, 224]),
        (&[358, 82, 416], &[464, 24]),
    ];
    // Vary the remaining cuts over four groups of eight cells,
    // then mirror the groups. Each column runs four times. That
    // adds 160 probes. The two middle groups retain the 31/32
    // cut in the sixth cell and its reflection at 1/32.
    const STAGGERED: [[&[u64]; 4]; 8] = [
        [&[64], &[64], &[488, 48], &[64, 488]],
        [&[], &[], &[24, 205], &[24]],
        [&[], &[72, 46], &[72, 46, 92, 224], &[92]],
        [&[160, 307, 416], &[160, 416], &[307, 448, 232], &[448]],
        [&[], &[], &[240, 228], &[]],
        [
            &[400, 288],
            &[102, 36],
            &[102, 36, 400, 496, 108],
            &[288, 496],
        ],
        [&[], &[], &[24], &[]],
        [&[], &[], &[56], &[]],
    ];
    // The 352 optional probes leave room for 160 gap splits.
    let mut left = extra.min(512);
    for optional in [false, true] {
        let sorted = cuts.len();
        for cell in 0..1u64 << ROOT_DEPTH {
            let lane = cell % 16;
            let index = lane.min(15 - lane) as usize;
            let column = group(cell);
            let (base, tail) = ANCHORS[index];
            let (parts, extra) = if optional {
                // In the denser group shift two edge probes to
                // complementary eighths while keeping the same cost.
                let cuts = match (index, column) {
                    (0, 2) => &[448, 96, 24][..],
                    (4, 2) => &[64, 304, 480][..],
                    _ => tail,
                };
                (cuts, &[][..])
            } else {
                (base, STAGGERED[index][column])
            };
            for &p in parts.iter().chain(extra) {
                let part = if lane < 8 { p } else { 512 - p };
                let x = cell * step + part * (step / 512);
                if x < EDGE || x > max - EDGE {
                    continue;
                }
                if optional {
                    if left == 0 {
                        cuts.sort_unstable();
                        return Ok(true);
                    }
                    left -= 1;
                }
                let Some(t) = sample(x, optional)? else {
                    return Ok(false);
                };
                if let Some(bit) = t.bit() {
                    cuts.push((x, bit));
                    if bracket(&cuts[..sorted], x).is_some_and(|(_, b)| b != bit) {
                        cuts.sort_unstable();
                        return Ok(true);
                    }
                }
            }
        }
        cuts.sort_unstable();
        if transitions(cuts) != 2 {
            return Ok(true);
        }
    }
    // The quarter shift and the extra cut near the edge leave
    // different spacings. Give the second and fourth cells and
    // their reflections a slightly wider stopping distance.
    let needs_split = |lo, span| {
        let threshold = match lo / step % 8 {
            1 | 6 => step * 5 / 32,
            3 | 4 => step * 9 / 64,
            _ => step / 8,
        };
        span > threshold
    };
    let mut gaps = std::collections::BinaryHeap::new();
    for ab in cuts.windows(2) {
        let [(lo, b), (hi, end)] = [ab[0], ab[1]];
        if b == end && needs_split(lo, hi - lo) {
            gaps.push((hi - lo, lo, b));
        }
    }
    'split: while left > 0 {
        let Some((span, lo, b)) = gaps.pop() else {
            break;
        };
        // Stagger the split near the consolidated landmarks.
        // Use the observed span, which can grow when a cached
        // label has no bit. Reflect the offset across the block.
        let cell = lo / step;
        let lane = cell % 16;
        let shift = match lane.min(15 - lane) {
            2 if span > step * 5 / 32 => span / 2 - span / 16,
            // In the outer blocks split the smaller gap near
            // the edge at a quarter. The inner blocks bisect.
            2 if matches!(cell / 16 % 4, 0 | 3) => span / 4,
            3 => span / 3,
            // Keep the cut near 2/5 in every block. Alternate
            // which end of the gap gets the quarter split.
            4 if matches!(group(cell), 1 | 3) => span - span / 4,
            4 => span / 4,
            _ => span / 2,
        };
        let split = if lane < 8 {
            lo + shift
        } else {
            lo + span - shift
        };
        // A cached split can lack a bit. Charge each neighbor
        // to the same allowance. Every queued gap spans > 64 values.
        for x in [split, split - 1, split + 1] {
            if left == 0 {
                break 'split;
            }
            left -= 1;
            let Some(t) = sample(x, true)? else {
                return Ok(false);
            };
            let Some(bit) = t.bit() else {
                continue;
            };
            cuts.push((x, bit));
            if b != bit {
                break 'split;
            }
            for (s, start) in [(x - lo, lo), (span - (x - lo), x)] {
                if needs_split(start, s) {
                    gaps.push((s, start, b));
                }
            }
            break;
        }
    }
    cuts.sort_unstable();
    Ok(true)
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
    if !single && depth == ROOT_DEPTH {
        return subdivide(width, cuts, remaining, sample);
    }
    let step = 1u64 << (width - ACTIVE_DEPTH);
    // A lone visible change after a label hit has had the full
    // 2,048-way sweep. Try just the midpoint in each equal bracket.
    let offsets = if single {
        vec![([1; 8], 2)]
    } else {
        pair_offsets(depth, step)
    };
    // On the first retry, spend the final two passes on the gaps
    // around the thirds. Keep rounded thirds in the two outer cells
    // of each four-cell block. Both passes use the same sorted grid.
    let thirds = if !single && depth == ROOT_DEPTH + 1 {
        2
    } else {
        0
    };
    let mut sorted = cuts.len();
    for pass in 0..offsets.len() + thirds {
        let high = pass > offsets.len();
        let offset = if let Some(&(parts, divisor)) = offsets.get(pass) {
            // The fine cells span at most 2^53 values, divisors <= 256.
            parts.map(|p| (step * p + divisor / 2) / divisor)
        } else {
            if !high {
                cuts.sort_unstable();
                sorted = cuts.len();
            }
            let third = (step * 21 + 32) / 64;
            [if high { step - third } else { third }; 8]
        };
        for i in 0..CELLS {
            if remaining == 0 {
                cuts.sort_unstable();
                return Ok(true);
            }
            let start = i * step;
            let x = if pass >= offsets.len() && matches!(i % 4, 1 | 2) {
                let Some(x) = split_third(&cuts[..sorted], start, step, high) else {
                    continue;
                };
                x
            } else {
                start + offset[(i % 8) as usize]
            };
            if x < edge || x > max - edge {
                continue;
            }
            let Some((_, end)) = bracket(&cuts[..sorted], x) else {
                continue;
            };
            remaining -= 1;
            let Some(t) = sample(x, true)? else {
                return Ok(false);
            };
            if let Some(bit) = t.bit() {
                cuts.push((x, bit));
                if bit != end {
                    cuts.sort_unstable();
                    return Ok(true);
                }
            }
        }
    }
    cuts.sort_unstable();
    Ok(true)
}

// Use blocks of eight cells so the two ends can be sampled differently
// while reflecting each lower cut at the other end of the block.
fn pair_offsets(depth: u32, step: u64) -> Vec<([u64; 8], u64)> {
    let fixed = |p, q| ([p; 8], q);
    let cycle = |[a, b, c, d]: [u64; 4], q| ([a, b, c, d, a, b, c, d], q);
    let alternating = |a, b, q| cycle([a, b, a, b], q);
    let mirror = |(mut parts, q): ([u64; 8], u64)| {
        parts.reverse();
        (parts.map(|p| q - p), q)
    };
    // After one flat sweep, stagger the cuts near 3/16 and 3/8.
    // After two, trade one in four 3/8 cuts for a rounded third.
    let first_retry = depth == ROOT_DEPTH + 1;
    let [quarter, middle, near, far] = if first_retry {
        [
            cycle([31, 36, 31, 31], 128),
            // In the fourth cell probe at 1/32. In the eighth move
            // 1/224 closer to the edge. Its mirror is at 109/112.
            ([24, 24, 24, 7, 24, 24, 24, 6], 224),
            // Move 1/16 to 3/40 in the second cell of each group
            // of four. Both round to two steps at width 16.
            cycle([10, 12, 5, 10], 160),
            // Use 11/64 in both middle cells and its reflection
            // at 53/64, keeping 25/128 in the two outer cells.
            cycle([25, 22, 22, 25], 128),
        ]
    } else if depth == ROOT_DEPTH + 2 {
        // Step down from 5/64 through 1/16 to 3/64 in
        // the second half of each group of four.
        [
            fixed(1, 4),
            fixed(3, 20),
            cycle([5, 4, 3, 3], 64),
            // In the cell with the 11/25 cut, probe just below
            // the midpoint. Keep a full step between the two cuts
            // on 16-bit inputs. The next pass reflects this one.
            // In the second cell of eight, bisect the gap from
            // 43/128 to 3/8. The mirror lands at 165/256.
            // At width 16 the new cut would repeat a rounded probe.
            if step == 32 {
                cycle([12, 12, 30, 12], 64)
            } else {
                ([48, 91, 124, 48, 48, 48, 124, 48], 256)
            },
        ]
    } else if depth == ACTIVE_DEPTH - 1 {
        // Alternate which side of a block reaches half as far from
        // the endpoint. Even a 16-bit word has 32 steps per fine cell.
        [
            fixed(1, 4),
            fixed(1, 8),
            ([2, 2, 2, 2, 1, 1, 1, 1], 48),
            // In the last cell of four, bisect the gap between
            // the eighth and quarter. Reflect it in the first.
            cycle([10, 10, 10, 9], 48),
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
    let center = if first_retry {
        // In cells where 9/32 replaced the first quarter cut,
        // try the original 31/128 here instead of 7/16.
        cycle([56, 31, 56, 56], 128)
    } else if split {
        fixed(7, 16)
    } else if depth == ROOT_DEPTH + 2 {
        // Stagger 11/25 and 3/7, on either side of 7/16.
        cycle([75, 75, 77, 75], 175)
    } else {
        fixed(3, 7)
    };
    let inner = match depth - ROOT_DEPTH {
        // In the central pair of cells move a cut toward the
        // sixth. Its mirror lands at 27/32.
        1 => ([47, 50, 47, 50, 20, 50, 47, 50], 128),
        2 => cycle([48, 43, 48, 48], 128),
        // In the second cell probe at 2/5. The mirror at 3/5 in
        // the seventh cell complements its existing 2/5 probe.
        3 => ([50, 48, 48, 45, 50, 45, 48, 45], 120),
        // After the last flat sweep, stagger the two end cells
        // around 5/16. At 16 bits, 21/64 would round back onto
        // that earlier cut in the reflected cell.
        5 if step > 32 => ([42, 48, 48, 48, 48, 48, 48, 35], 128),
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
    if depth == LAST_RETRY {
        // The flat sweep has already sampled near the thirds. Start
        // in the outer eighths and switch sides in adjacent cells.
        parts[0] = alternating(1, 7, 8);
        parts[3] = fixed(1, 2);
        parts[6] = alternating(7, 1, 8);
        // Two earlier nonbinary samples in every cell already
        // supplement the eighths. Stop after filling the coarse gaps.
        parts.truncate(7);
    } else if !first_retry {
        // The quarters are already covered. Alternate the final
        // split on either side of the midpoint in a single pass.
        parts.push(alternating(2, 5, 7));
    }
    parts
}
