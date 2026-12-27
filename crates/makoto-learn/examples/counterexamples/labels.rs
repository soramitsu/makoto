//! Compare what the label-only learner actually observes. Scoring gets
//! the panel and the two reference functions only after both fits finish.
use super::Trial;
use makoto_learn::induction::{
    learn_opaque, Costs, Program, Ranking, Stats, MAX_OPAQUE_QUERIES, QUERY_LIMIT, WORK_LIMIT,
};
use std::collections::HashSet;

pub(super) const HEADER: &str = "case,width,seed,query_limit,training,queries,alternate_queries,found,checks,different_answers,misses,alternate_misses,same_transcript,same_expression,extra_queries,extra_misses,alternate_extra_misses,same_full_transcript";

struct Run {
    model: Program,
    stats: Stats,
    observations: Vec<([u64; 2], u64)>,
    extra_misses: usize,
}

fn fit(
    rows: &[Vec<u64>],
    w: u32,
    costs: &Costs,
    limit: usize,
    teacher: impl Fn(&[u64]) -> u64,
) -> Run {
    let mut observations = Vec::with_capacity(rows.len() + limit);
    let mut seen = HashSet::with_capacity(rows.len() + limit);
    let mut observe = |r: &[u64]| {
        let pair = [r[0], r[1]];
        assert!(seen.insert(pair), "duplicate label request");
        let y = teacher(r);
        observations.push((pair, y));
        y
    };
    let labels: Vec<_> = rows.iter().map(|r| observe(r)).collect();
    let mut stats = Stats::default();
    let model = learn_opaque(
        rows,
        &[w, w],
        &labels,
        w,
        |r| Ok(observe(r)),
        Ranking::Adaptive(costs),
        WORK_LIMIT,
        &[],
        &[],
        limit,
        &mut stats,
    )
    .unwrap();
    assert_eq!(observations.len(), rows.len() + stats.queries);
    assert!(stats.queries <= limit);
    let c = stats.coverage;
    assert_eq!(
        (c.probe_values, c.guided_queries, c.feedback_queries),
        (0, 0, 0)
    );

    // Test the unused allowance separately. The first word traverses
    // distinct strata in bit-reversed order. The second uses a separate
    // stream. Neither depends on the exception generator or the panel.
    let mut extra_misses = 0;
    let mut state = 0x243f_6a88_85a3_08d3;
    for i in 0u64.. {
        if observations.len() == rows.len() + limit {
            break;
        }
        let row = [
            i.reverse_bits() >> (64 - w),
            super::draw(&mut state, u64::MAX >> (64 - w)),
        ];
        if seen.insert(row) {
            let y = teacher(&row);
            extra_misses += usize::from(model.predict(&row) != Some(y));
            observations.push((row, y));
        }
    }
    Run {
        model,
        stats,
        observations,
        extra_misses,
    }
}

// Permute the flipped bits without moving any exceptions. The mixed
// family's first flip is the observable boundary case, so leave it alone.
fn alternate(case: &str, x: u64, y: u64, answer: u64) -> u64 {
    let base = x ^ y;
    let flip = match (case, answer ^ base) {
        (_, 0) => 0,
        ("mixed", 1) => 1,
        ("mixed", 4) => 2,
        ("multi_wide", 4) => 8,
        (_, 1) => 2,
        (_, 2) => 4,
        (_, 4 | 8) => 1,
        _ => unreachable!("expected a one-bit exception"),
    };
    base ^ flip
}

pub(super) fn compare(
    trial: &Trial<'_>,
    case: &str,
    panel: &[[u64; 2]],
    teacher: impl Fn(&[u64]) -> u64,
    reference: impl Fn(u64, u64) -> u64,
) {
    let training = trial.rows.len();
    for limit in [QUERY_LIMIT, MAX_OPAQUE_QUERIES] {
        let a = fit(trial.rows, trial.w, trial.costs, limit, &teacher);
        let b = fit(trial.rows, trial.w, trial.costs, limit, |r| {
            alternate(case, r[0], r[1], teacher(r))
        });
        assert_eq!(a.observations[..training], b.observations[..training]);
        let (qa, qb) = (a.stats.queries, b.stats.queries);
        let same = a.observations[..training + qa] == b.observations[..training + qb];
        let full = a.observations == b.observations;
        let fields = ["x".to_owned(), "y".to_owned()];
        let same_model =
            a.model.expression(&fields).unwrap() == b.model.expression(&fields).unwrap();
        if same {
            assert_eq!(a.stats, b.stats);
            assert!(same_model);
        }

        let (mut different, mut misses, mut other_misses) = (0, 0, 0);
        for r @ &[x, y] in panel {
            let label = reference(x, y);
            let other = alternate(case, x, y, label);
            different += usize::from(label != other);
            misses += usize::from(a.model.predict(r) != Some(label));
            other_misses += usize::from(b.model.predict(r) != Some(other));
        }
        assert!(different > 0);
        if same_model {
            assert!(misses + other_misses >= different);
        }
        if case == "multi_tail" {
            // Positive control. A probe reaches a changed label here.
            assert!(!same && !full && !same_model);
            assert_eq!((misses, other_misses), (0, 0));
        }
        println!(
            "{case},{},{},{limit},{training},{qa},{qb},{},{},{different},{misses},{other_misses},{same},{same_model},{},{},{},{full}",
            trial.w, trial.seed, a.stats.coverage.found, panel.len(), limit - qa,
            a.extra_misses, b.extra_misses,
        );
    }
}
