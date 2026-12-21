//! Counterexample-guided program induction on anonymous, whole scalar values.
//! Inputs arrive as typed records flattened at field boundaries. No source,
//! operator shortlist, per-bit labels or decomposition of a word is supplied.
mod program;
mod search;
#[cfg(test)]
mod tests;

use crate::interventions::support;
pub use program::{Op, Program, Round, Step};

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
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
) -> Result<Program, String> {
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
        if answers.len() >= 65536 {
            return Err("induction exceeded the additional teacher query budget".to_string());
        }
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

    // Start with one witness. A representative must survive every training
    // example and intervention. Rebuilding on a new witness recovers terms
    // previously merged with a representative that made a different prediction.
    let mut witnesses = vec![&data[0]];
    let mut rounds = Vec::new();
    let mut fuel = 1 << 24;
    loop {
        let (code, round) = search::solve(&types, output, &witnesses, &mut fuel)?;
        rounds.push(round);
        let mut model = Program {
            code,
            queries: answers.len(),
            rounds,
        };
        let failure = data
            .iter()
            .find(|e| model.predict(&e.row) != Some(e.answer));
        if let Some(failed) = failure {
            if witnesses.iter().any(|e| e.row == failed.row) {
                return Err("inconsistent whole-value observations".into());
            }
            witnesses.push(failed);
            rounds = model.rounds;
        } else {
            for step in &mut model.code {
                if let Op::Field(i) = &mut step.op {
                    *i = columns[*i];
                }
            }
            return Ok(model);
        }
    }
}
