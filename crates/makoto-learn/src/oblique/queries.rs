//! Binary cut queries on a finite pool. Initial directions vote once per
//! distinct gap. Inferred directions count possible integer offsets.
use super::directions;
use crate::geometry;
use std::ops::Range;

#[derive(Debug)]
pub struct Trace {
    pub samples: geometry::Trace,
    /// Surviving oriented gaps after each query through the cut phase.
    pub remaining: Vec<usize>,
    /// Number of additional queries made to distinguish inferred normals.
    pub refinements: usize,
    /// "agreement", "budget" or "interpolation" (fallback to general probing).
    pub stop: &'static str,
}

struct Cuts {
    rank: Vec<u16>,
    // A threshold k means rank <= k. The first label may be on either side.
    first_low: Range<usize>,
    first_high: Range<usize>,
}

impl Cuts {
    fn restrict(&mut self, i: usize, same: bool) {
        let r = usize::from(self.rank[i]);
        let (low, high) = if same {
            (&mut self.first_low, &mut self.first_high)
        } else {
            (&mut self.first_high, &mut self.first_low)
        };
        low.start = low.start.max(r);
        high.end = high.end.min(r);
    }

    fn count(&self) -> usize {
        self.first_low.len() + self.first_high.len()
    }

    // Count cuts predicting a response different from the first one.
    fn vote(&self, votes: &mut [usize]) {
        let below = |cuts: &Range<usize>, r: usize| cuts.end.min(r).saturating_sub(cuts.start);
        for (v, &rank) in votes.iter_mut().zip(&self.rank) {
            let r = usize::from(rank);
            *v += below(&self.first_low, r) + self.first_high.len() - below(&self.first_high, r);
        }
    }
}

fn columns(rows: &[Vec<i64>]) -> Result<Vec<Cuts>, String> {
    let mut result = Vec::new();
    let mut ordered = Vec::with_capacity(rows.len());
    for coordinate in directions(rows[0].len()) {
        ordered.clear();
        for (i, row) in rows.iter().enumerate() {
            let value = coordinate
                .value(row)
                .ok_or("geometry coordinate overflow")?;
            ordered.push((value, i));
        }
        ordered.sort_unstable_by_key(|p| p.0);
        let mut previous = ordered[0].0;
        let mut rank = vec![0; rows.len()];
        let mut k = 0u16;
        for &(v, i) in &ordered {
            if v != previous {
                k += 1;
                previous = v;
            }
            rank[i] = k;
        }
        if k > 0 {
            result.push(Cuts {
                rank,
                first_low: 0..usize::from(k),
                first_high: 0..usize::from(k),
            });
        }
    }
    // For example |x| and x give identical orders on unsigned inputs.
    result.sort_unstable_by(|a, b| a.rank.cmp(&b.rank));
    result.dedup_by(|a, b| a.rank == b.rank);
    Ok(result)
}

enum Decision {
    Query(usize),
    Agreement,
    NoCut,
}

// The simple cuts may agree while other slopes could still separate the
// observations. Sum their votes without materializing all thresholds. Each
// integer offset between the two classes contributes one vote. The largest
// total fits in u64 even for (129² + 33²) directions spanning the full
// 32-bit input range with coefficients up to 64.
fn refine(
    rows: &[Vec<i64>],
    indices: &[usize],
    labels: &[Vec<i64>],
    seed_votes: &[usize],
    seed_total: usize,
) -> Decision {
    let mut low = Vec::new();
    let mut high = Vec::new();
    for (&i, y) in indices.iter().zip(labels) {
        if y == &labels[0] {
            low.push(rows[i].as_slice());
        } else {
            high.push(rows[i].as_slice());
        }
    }
    let mut votes = vec![0u64; rows.len()];
    let mut total = 0u64;
    for s in super::separators(&low, &high) {
        let lo = s.first.min(s.second);
        let hi = s.first.max(s.second);
        total += s.first.abs_diff(s.second);
        for (x, v) in rows.iter().zip(&mut votes) {
            *v += s.project(x).clamp(lo, hi).abs_diff(s.first);
        }
    }
    // At this point any surviving seed cuts are unanimous on each row.
    // Keep their verdict in the vote in case it differs from all new slopes.
    let mut best = 0;
    let mut next = None;
    for (i, n) in votes.into_iter().enumerate() {
        let yes = n + seed_votes[i] as u64;
        let score = yes.min(total + seed_total as u64 - yes);
        if score > best {
            best = score;
            next = Some(i);
        }
    }
    if total == 0 && seed_total == 0 {
        return Decision::NoCut;
    }
    next.map_or(Decision::Agreement, Decision::Query)
}

/// Use at most `budget` labels to distinguish projected cuts on a pool.
/// Stop early only after seeing two responses and resolving every remaining
/// disagreement in this finite hypothesis class. A third response or no
/// possible cut triggers ordinary adaptive interpolation with the same budget.
/// Agreement neither identifies the true formula nor guarantees an unseen label.
pub fn probe(
    rows: &[Vec<i64>],
    budget: usize,
    mut measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
) -> Result<Trace, String> {
    geometry::validate(rows, budget)?;
    if rows
        .iter()
        .flatten()
        .any(|&x| x < i64::from(i32::MIN) || x > i64::from(u32::MAX))
    {
        return Err("geometry requires 32-bit input coordinates".into());
    }
    let mut columns = columns(rows)?;
    let mut remaining = Vec::new();
    let mut indices = Vec::new();
    let mut labels: Vec<Vec<i64>> = Vec::new();
    let mut other = None;
    let mut votes = vec![0; rows.len()];
    let mut seen = vec![false; rows.len()];
    let mut next = (0..rows.len()).min_by_key(|&i| &rows[i]).unwrap();
    let mut stop = "budget";
    let mut refinements = 0;
    for slot in 0..budget {
        let y = measure(next)?;
        if !(1..=8).contains(&y.len()) || labels.first().is_some_and(|v| v.len() != y.len()) {
            return Err(format!(
                "expected consistent 1..=8 outputs at pool row {next}"
            ));
        }
        seen[next] = true;
        indices.push(next);
        labels.push(y);
        let same = labels[slot] == labels[0];
        let binary = same || labels[slot] == labels[*other.get_or_insert(slot)];
        if !binary {
            columns.clear();
        }
        columns.retain_mut(|c| {
            c.restrict(next, same);
            c.count() > 0
        });
        let total = columns.iter().map(Cuts::count).sum::<usize>();
        remaining.push(total);
        // Before observing the other label, probe where most cuts would
        // change. Afterwards split the possible explanations as evenly as possible.
        votes.fill(0);
        for c in &columns {
            c.vote(&mut votes);
        }
        let mut best = 0;
        for (i, &n) in votes.iter().enumerate() {
            let score = if other.is_some() { n.min(total - n) } else { n };
            if !seen[i] && score > best {
                best = score;
                next = i;
            }
        }
        if best > 0 {
            continue;
        }
        let decision = if binary && other.is_some() && rows[0].len() == 2 {
            refine(rows, &indices, &labels, &votes, total)
        } else if total == 0 {
            Decision::NoCut
        } else {
            Decision::Agreement
        };
        match decision {
            Decision::Query(i) => {
                debug_assert!(!seen[i]);
                if slot + 1 < budget {
                    refinements += 1;
                }
                next = i;
            }
            Decision::NoCut => {
                let prefix = indices.into_iter().zip(labels).collect();
                return Ok(Trace {
                    samples: geometry::resume(rows, budget, measure, prefix)?,
                    remaining,
                    refinements,
                    stop: "interpolation",
                });
            }
            Decision::Agreement => {
                debug_assert!(other.is_some());
                stop = "agreement";
                break;
            }
        }
    }
    Ok(Trace {
        samples: geometry::Trace {
            indices,
            labels,
            views: vec![],
        },
        remaining,
        refinements,
        stop,
    })
}
