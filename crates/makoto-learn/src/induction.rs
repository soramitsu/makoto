//! Counterexample-guided program induction on anonymous, whole scalar values.
//! The expression search sees typed records and whole answers. Optional
//! guided probes use a checked teacher's comparisons to select more inputs.
mod bit;
mod comparisons;
mod costs;
mod counterexamples;
mod explore;
mod feedback;
mod opaque;
mod probes;
mod program;
mod schedule;
mod search;
#[cfg(test)]
mod tests;

use crate::interventions::support;
pub use bit::comparison_bit;
pub use costs::Costs;
pub use counterexamples::{
    learn_checked, learn_checked_with_core, learn_checked_with_options, learn_opaque,
    learn_with_bit, learn_with_feedback, Counterexamples, Coverage,
};
pub use program::{Op, Program, Round, Step};

/// Work is shared across counterexample rounds and any size-order retry.
pub const WORK_LIMIT: usize = 1 << 24;
/// Default maximum number of additional teacher calls, including interventions.
pub const QUERY_LIMIT: usize = 1 << 16;
/// Opt-in ceiling for retaining wide probes and a complete byte-pair grid.
pub const MAX_OPAQUE_QUERIES: usize = 1 << 17;

#[derive(Clone, Copy, Debug)]
pub enum Ranking<'a> {
    Size,
    Learned(&'a Costs),
    /// Compare progress on the same observations before assigning the remaining work.
    Adaptive(&'a Costs),
}

/// Counters include unsuccessful searches. Peak classes counts retained
/// representatives in one bank, which is discarded before the next attempt.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub work: usize,
    /// Work spent in syntax-size order, including unsuccessful trials.
    pub size_work: usize,
    /// Order of the accepted expression, or None when fitting failed.
    pub selected_size: Option<bool>,
    pub candidates: usize,
    pub peak_classes: usize,
    pub queries: usize,
    pub rounds: usize,
    pub fallbacks: usize,
    pub coverage: Coverage,
}

struct Example {
    row: Vec<u64>,
    answer: u64,
}

/// Start from full observations. Isolate fields with witnessed effects by
/// changing groups of inputs and asking the teacher for one whole answer.
/// Reconstruct the queries from the answer tape after the columns are known,
/// so no second full-width observation matrix is needed.
pub fn learn(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    teacher: impl FnMut(&[u64]) -> Result<u64, String>,
) -> Result<Program, String> {
    learn_with(
        rows,
        widths,
        labels,
        output,
        teacher,
        Ranking::Size,
        WORK_LIMIT,
        &mut Stats::default(),
    )
}

/// Use a fixed cost model or the original syntax-size ordering. The stats
/// are reset on entry and available even when the search exhausts its budget.
#[allow(clippy::too_many_arguments)]
pub fn learn_with(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
    ranking: Ranking<'_>,
    budget: usize,
    stats: &mut Stats,
) -> Result<Program, String> {
    *stats = Stats::default();
    if !(1..=WORK_LIMIT).contains(&budget) {
        return Err(format!("induction work budget must be in 1..={WORK_LIMIT}"));
    }
    let fits = |x: u64, w: u32| x <= u64::MAX >> (64 - w);
    if rows.len() < 2
        || rows.len() != labels.len()
        || widths.is_empty()
        || program::integer(output).is_none()
        || widths
            .iter()
            .any(|&w| w != 1 && program::integer(w).is_none())
        || labels.iter().any(|&y| !fits(y, output))
        || rows.iter().any(|row| {
            row.len() != widths.len() || row.iter().zip(widths).any(|(&x, &w)| !fits(x, w))
        })
    {
        return Err("invalid unsigned program observations".into());
    }
    let mut answers = Vec::new();
    let mut query = |row: &[u64]| {
        if answers.len() >= QUERY_LIMIT {
            return Err("induction exceeded the additional teacher query budget".to_string());
        }
        stats.queries += 1;
        let y = teacher(row)?;
        if !fits(y, output) {
            return Err("intervention exceeded the result type".into());
        }
        answers.push(y);
        Ok(i128::from(y))
    };
    let zero = vec![0; widths.len()];
    let origin = query(&zero)?;
    let fields = support(rows, labels, origin, &mut query)?;
    let columns: Vec<_> = fields.iter().copied().collect();
    let types: Vec<_> = columns.iter().map(|&j| widths[j]).collect();
    let count = rows.len() + answers.len();
    if columns.len() > (1 << 25) / count {
        return Err("induction exceeded the observation memory budget".into());
    }
    let example = |row: &[u64], answer| Example {
        row: columns.iter().map(|&j| row[j]).collect(),
        answer,
    };
    let mut data: Vec<_> = rows
        .iter()
        .zip(labels)
        .map(|(r, &y)| example(r, y))
        .collect();
    data.push(example(&zero, answers[0]));
    let mut tape = answers[1..].iter();
    let again = support(rows, labels, origin, &mut |row| {
        let &y = tape.next().ok_or("unexpected intervention during replay")?;
        data.push(example(row, y));
        Ok(i128::from(y))
    })?;
    if fields != again || tape.next().is_some() {
        return Err("program intervention trace changed during replay".into());
    }

    let mut model =
        schedule::fit(&types, output, &data, ranking, budget, &[], stats).map_err(str::to_owned)?;
    model.queries = answers.len();
    for step in &mut model.code {
        if let Op::Field(i) = &mut step.op {
            *i = columns[*i];
        }
    }
    Ok(model)
}
