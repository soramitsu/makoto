//! Fit directly to an absolute error limit. Each label y permits the integer
//! interval [y-E, y+E]. A leaf exists iff these intervals intersect, or
//! equivalently if the label range has width at most 2E.
use super::{Sample, Tree};

// Match the largest depth-eight greedy tree. Bound the extra work for
// multivariate lookahead separately from sorting and the single-axis scans.
const MAX_LEAVES: usize = 256;
const MAX_LOOKAHEAD_VISITS: usize = 1 << 22;

struct Segment {
    first: i64,
    last: i64,
    low: i64,
    high: i64,
}

// Keep equal keys together. Extending the first feasible segment as far as
// possible can only shorten or remove later segments, so repeating this step
// minimizes the leaf count for this coordinate. The validated inputs and
// labels are in i32::MIN..=u32::MAX, so all differences fit i64.
fn segments<'a>(
    rows: impl Iterator<Item = &'a Sample>,
    feature: usize,
    width: i64,
    limit: usize,
) -> Option<Vec<Segment>> {
    let mut rows = rows.peekable();
    let mut pieces: Vec<Segment> = vec![];
    while let Some(row) = rows.next() {
        let key = row.x[feature];
        let (mut low, mut high) = (row.y, row.y);
        while let Some(tied) = rows.next_if(|r| r.x[feature] == key) {
            low = low.min(tied.y);
            high = high.max(tied.y);
        }
        if high - low > width {
            return None;
        }
        if let Some(last) = pieces.last_mut() {
            let lo = last.low.min(low);
            let hi = last.high.max(high);
            if hi - lo <= width {
                last.last = key;
                last.low = lo;
                last.high = hi;
                continue;
            }
        }
        if pieces.len() == limit {
            return None;
        }
        pieces.push(Segment {
            first: key,
            last: key,
            low,
            high,
        });
    }
    Some(pieces)
}

fn balance(feature: usize, pieces: &[Segment]) -> Tree {
    if let [piece] = pieces {
        return Tree::Leaf(piece.low + (piece.high - piece.low) / 2);
    }
    let (a, b) = pieces.split_at(pieces.len() / 2);
    let last = a.last().unwrap().last;
    Tree::Split {
        feature,
        threshold: last + (b[0].first - last) / 2,
        left: Box::new(balance(feature, a)),
        right: Box::new(balance(feature, b)),
    }
}

// All callers select nonempty subsets. Prefer fewer leaves, then the earlier
// feature. A filtered column retains its order without another sort.
fn projected(
    columns: &[Vec<&Sample>],
    keep: impl Fn(&Sample) -> bool,
    width: i64,
    mut limit: usize,
) -> Option<(usize, Tree)> {
    let mut best = None;
    for (feature, column) in columns.iter().enumerate() {
        let rows = column.iter().copied().filter(|s| keep(s));
        if let Some(pieces) = segments(rows, feature, width, limit) {
            limit = pieces.len() - 1;
            best = Some((feature, pieces));
            if limit == 0 {
                break;
            }
        }
    }
    best.map(|(feature, pieces)| (pieces.len(), balance(feature, &pieces)))
}

pub(crate) fn fit(rows: &[Sample], error: u32) -> Option<Tree> {
    let width = 2 * i64::from(error);
    let columns: Vec<_> = (0..rows[0].x.len())
        .map(|feature| {
            let mut column: Vec<_> = rows.iter().collect();
            column.sort_unstable_by_key(|s| s.x[feature]);
            column
        })
        .collect();
    let best = projected(&columns, |_| true, width, MAX_LEAVES);
    let leaves = best.as_ref().map_or(usize::MAX, |(n, _)| *n);
    if columns.len() > 1 && leaves > 3 {
        if let Some(tree) = lookahead(&columns, width, leaves) {
            return Some(tree);
        }
    }
    best.map(|(_, tree)| tree)
}

// Each child of a depth-two tree needs at most one threshold on one
// coordinate. Try every distinct root if the whole sweep fits the work
// limit. A skipped sweep makes no infeasibility claim.
fn lookahead(columns: &[Vec<&Sample>], width: i64, mut leaves: usize) -> Option<Tree> {
    let cuts = columns
        .iter()
        .enumerate()
        .map(|(feature, column)| {
            column
                .windows(2)
                .filter(|w| w[0].x[feature] != w[1].x[feature])
                .count()
        })
        .sum::<usize>();
    if cuts > MAX_LOOKAHEAD_VISITS / columns[0].len() / columns.len() / 2 {
        return None;
    }

    let mut best = None;
    for (feature, column) in columns.iter().enumerate() {
        for pair in column.windows(2) {
            let (a, b) = (pair[0].x[feature], pair[1].x[feature]);
            if a == b {
                continue;
            }
            let threshold = a + (b - a) / 2;
            let Some((n, left)) = projected(columns, |s| s.x[feature] <= threshold, width, 2)
            else {
                continue;
            };
            let Some((m, right)) = projected(columns, |s| s.x[feature] > threshold, width, 2)
            else {
                continue;
            };
            if n + m < leaves {
                leaves = n + m;
                best = Some(Tree::Split {
                    feature,
                    threshold,
                    left: Box::new(left),
                    right: Box::new(right),
                });
                // One- and two-leaf trees were already ruled out.
                if leaves == 3 {
                    return best;
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests;
