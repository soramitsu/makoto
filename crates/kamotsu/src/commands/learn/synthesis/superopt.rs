//! Best-first search with a fixed budget for non-identity proposals.
//! Only proved, measured nodes can have children. Timing never discharges
//! a proof obligation, and the original is always available as a fallback.
use super::{benchmark, neighbors, Candidate};
use serde_json::{json, Value as Json};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy)]
pub(in crate::commands::learn) struct SearchOptions {
    pub(in crate::commands::learn) budget: usize,
    pub(in crate::commands::learn) confidence: u8,
    pub(in crate::commands::learn) tune_compiler: bool,
}

type Proposal = (&'static str, String);

struct Frontier {
    parent: usize,
    cost: f64,
    pending: VecDeque<Proposal>,
}

pub(super) struct Search {
    remaining: usize,
    seen: BTreeSet<String>,
    frontier: Vec<Frontier>,
    seeds: Vec<Proposal>,
}

impl Search {
    pub(super) fn new(options: SearchOptions, seeds: Vec<Proposal>, original: &str) -> Self {
        Self {
            remaining: options.budget,
            seen: BTreeSet::from([canonical(original)]),
            frontier: vec![],
            seeds,
        }
    }

    // Each newly proved node supplies a bounded neighborhood. Keep the
    // original one-pass schedules as additional edges out of the root.
    pub(super) fn admit(&mut self, parent: usize, body: &str, speedup: f64) {
        if self.remaining == 0 {
            return;
        }
        let mut pending = neighbors::neighbors(body, self.remaining.min(16));
        if parent == 0 {
            let pos = pending.len().min(4);
            pending.splice(pos..pos, self.seeds.drain(..).take(self.remaining.min(8)));
        }
        if !pending.is_empty() {
            self.frontier.push(Frontier {
                parent,
                cost: 1.0 / speedup,
                pending: pending.into(),
            });
        }
    }

    // Each pass takes one proposal per parent, fastest first, until the
    // batch fills. A rejected proposal spends budget and cannot reproduce.
    pub(super) fn next(&mut self) -> Vec<(usize, Proposal)> {
        self.frontier
            .sort_by(|a, b| a.cost.total_cmp(&b.cost).then(a.parent.cmp(&b.parent)));
        let mut next = vec![];
        let width = self.remaining.min(4);
        while next.len() < width && !self.frontier.is_empty() {
            for node in &mut self.frontier {
                while let Some(proposal) = node.pending.pop_front() {
                    if proposal.1.len() <= 65536 && self.seen.insert(canonical(&proposal.1)) {
                        next.push((node.parent, proposal));
                        break;
                    }
                }
                if next.len() == width {
                    break;
                }
            }
            self.frontier.retain(|n| !n.pending.is_empty());
        }
        self.remaining -= next.len();
        next
    }
}

fn canonical(body: &str) -> String {
    makoto_syntax::format(&format!("fn candidate() {body}")).unwrap_or_else(|_| body.to_owned())
}

// Exact one-sided sign test on 16 fresh process medians, not on the
// individual batches inside a process. Ties count against replacement.
// Under the null, P(W >= 12) = 2517/65536 and P(W >= 14) = 137/65536.
const RUNS: usize = 16;
fn significant(wins: usize, confidence: u8) -> bool {
    wins >= if confidence == 99 { 14 } else { 12 }
}

pub(super) fn decide(
    pool: &[Candidate],
    scores: &[(usize, f64)],
    attempts: &mut [Json],
    confidence: u8,
    held_out: bool,
) -> Result<(usize, Json), String> {
    // Nominate exactly one candidate *before* seeing the independent
    // validation timings. Do not try runners-up on the same holdout.
    let nominee = scores
        .iter()
        .filter(|&&(i, _)| i != 0)
        .min_by(|a, b| a.1.total_cmp(&b.1))
        .map(|&(i, _)| i);
    let Some(index) = nominee else {
        return Ok((0, json!({"reason":"no distinct proved alternative"})));
    };
    let candidate = pool
        .iter()
        .find(|c| c.index == index)
        .ok_or("missing nominee")?;
    let mut trials = Vec::with_capacity(RUNS);
    for round in 0..RUNS {
        trials.push(
            candidate
                .bench
                .sample(&pool[0].bench, round % 2 == 1, held_out)?,
        );
    }
    let votes = trials
        .iter()
        .filter(|r| r["speedup"].as_f64().is_some_and(|s| s > 1.))
        .count();
    let validation = benchmark::StateBench::summarize::<RUNS>(trials.try_into().unwrap());
    let speedup = validation["pooled_speedup"]
        .as_f64()
        .ok_or("missing validation speedup")?;
    attempts[index]["validation"] = validation;
    let improved = significant(votes, confidence)
        && speedup > 1.0
        && attempts[index]["confirmation"]["pooled_speedup"]
            .as_f64()
            .is_some_and(|s| s > 1.);
    Ok((
        if improved { index } else { 0 },
        json!({
            "nominee":index, "method":"one-sided paired sign test", "confidence_percent":confidence,
            "held_out_rows":held_out, "runs":RUNS, "wins":votes, "pooled_speedup":speedup,
            "improved":improved,
        }),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_process_thresholds() {
        assert!(!significant(11, 95));
        assert!(significant(12, 95));
        assert!(!significant(13, 99));
        assert!(significant(14, 99));
    }

    #[test]
    fn expand_only_admitted_parents_and_bound_unique_work() {
        let options = SearchOptions {
            budget: 6,
            confidence: 95,
            tune_compiler: false,
        };
        let original = "{ 0 }";
        let seeds = (1..=8).map(|n| ("test", format!("{{ {n} }}"))).collect();
        let mut q = Search::new(options, seeds, original);
        assert!(q.next().is_empty());
        q.admit(0, original, 1.);
        let first = q.next();
        assert_eq!(first.len(), 4);
        assert!(first.iter().all(|(parent, _)| *parent == 0));
        q.admit(2, "{ if b { return 1; } return 0; }", 2.);
        let second = q.next();
        assert_eq!(second.len(), 2);
        assert!(second.iter().all(|(parent, _)| matches!(parent, 0 | 2)));
        assert!(q.next().is_empty());
    }
}
