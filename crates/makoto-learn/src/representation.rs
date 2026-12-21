//! Learn coordinates for anonymous integer fields and one scalar answer.
//! Additional interventions are labeled by the caller. There is no output
//! decomposition: all terms contribute to the same checked integer sum.
mod emit;
mod places;
#[cfg(test)]
mod tests;

use crate::interventions::{support, Response};

/// An unsplit scalar has just scale 1. A later scale terminates the
/// preceding place. For example [1, 10] gives the units and the quotient.
#[derive(Debug, PartialEq, Eq)]
pub struct Axis {
    pub column: usize,
    pub scales: Vec<u64>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Term {
    pub coefficient: i128,
    /// Pairs of axis index and place index.
    pub factors: Vec<(usize, usize)>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Model {
    pub axes: Vec<Axis>,
    pub terms: Vec<Term>,
    pub intercept: i128,
    pub output_width: u32,
    pub queries: usize,
}

impl Axis {
    fn digit(&self, x: u64, i: usize) -> u64 {
        let p = self.scales[i];
        let q = x / p;
        match self.scales.get(i + 1) {
            Some(&next) => q % (next / p),
            None => q,
        }
    }
}

impl Model {
    // Partial fits may have signed residuals or temporarily exceed the
    // result type. Check the declared range only at the prediction boundary.
    fn value(&self, row: &[u64]) -> Option<i128> {
        let mut sum = self.intercept;
        for term in &self.terms {
            let mut v = term.coefficient;
            for &(a, i) in &term.factors {
                let axis = &self.axes[a];
                v = v.checked_mul(i128::from(axis.digit(*row.get(axis.column)?, i)))?;
                if v == 0 {
                    break;
                }
            }
            sum = sum.checked_add(v)?;
        }
        Some(sum)
    }

    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        let value = u64::try_from(self.value(row)?).ok()?;
        (value <= maximum(self.output_width)).then_some(value)
    }
}

fn maximum(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}

fn residual(m: &Model, row: &[u64], y: i128) -> Result<i128, String> {
    m.value(row)
        .and_then(|v| y.checked_sub(v))
        .ok_or_else(|| "numeric expansion exceeds i128".into())
}

// Remove coordinates while the current prediction is still wrong. Recheck
// after each sweep because an interaction can mask a lower-order term.
// At a minimal witness, probe its unit product for the new coefficient.
fn interaction(m: &Model, row: &[u64], query: Response<'_>) -> Result<Term, String> {
    let mut probe = vec![0; row.len()];
    let mut factors = Vec::new();
    for (j, a) in m.axes.iter().enumerate() {
        probe[a.column] = row[a.column];
        for i in 0..a.scales.len() {
            if a.digit(row[a.column], i) != 0 {
                factors.push((j, i));
            }
        }
    }
    loop {
        let before = factors.len();
        let mut kept = Vec::new();
        for (j, i) in factors {
            let a = &m.axes[j];
            let original = probe[a.column];
            probe[a.column] -= a.digit(original, i) * a.scales[i];
            if residual(m, &probe, query(&probe)?)? == 0 {
                probe[a.column] = original;
                kept.push((j, i));
            }
        }
        factors = kept;
        if factors.len() == before {
            break;
        }
    }
    if factors.is_empty() || m.terms.iter().any(|t| t.factors == factors) {
        return Err("residual is not multilinear in the learned coordinates".into());
    }
    probe.fill(0);
    for &(j, i) in &factors {
        let a = &m.axes[j];
        probe[a.column] += a.scales[i];
    }
    let coefficient = residual(m, &probe, query(&probe)?)?;
    if coefficient == 0 {
        return Err("unit intervention cannot explain the observed residual".into());
    }
    Ok(Term {
        coefficient,
        factors,
    })
}

fn construct(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output_width: u32,
    mut query: Response<'_>,
) -> Result<Model, String> {
    let mut probe = vec![0; widths.len()];
    let intercept = query(&probe)?;
    let columns = support(rows, labels, intercept, query)?;
    let mut m = Model {
        axes: vec![],
        terms: vec![],
        intercept,
        output_width,
        queries: 0,
    };
    // Vary one scalar at a time against diverse training backgrounds.
    // This bounds the number of contexts, never the number of parents.
    let contexts = &rows[..rows.len().min(32)];
    for column in columns {
        let scales = places::infer(column, maximum(widths[column]), contexts, &mut query)?;
        for (i, &p) in scales.iter().enumerate() {
            probe[column] = p;
            let coefficient = query(&probe)? - intercept;
            if coefficient != 0 {
                m.terms.push(Term {
                    coefficient,
                    factors: vec![(m.axes.len(), i)],
                });
            }
        }
        probe[column] = 0;
        m.axes.push(Axis { column, scales });
    }
    // Counterexamples drive both interaction order and the number of terms.
    loop {
        let before = m.terms.len();
        for (row, &y) in rows.iter().zip(labels) {
            while residual(&m, row, i128::from(y))? != 0 {
                let term = interaction(&m, row, query)?;
                m.terms.push(term);
            }
        }
        if before == m.terms.len() {
            return Ok(m);
        }
    }
}

/// Infer one numerical expansion. `teacher` handles full scalar rows and
/// returns the whole answer. The initial labels are supplied separately.
/// A global query budget bounds work, with no term degree or fan-in cutoff.
pub fn learn(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output_width: u32,
    mut teacher: impl FnMut(&[u64]) -> Result<u64, String>,
) -> Result<Model, String> {
    if rows.len() < 2
        || rows.len() != labels.len()
        || widths.is_empty()
        || !(1..=64).contains(&output_width)
        || widths.iter().any(|w| !(1..=64).contains(w))
        || rows
            .iter()
            .any(|r| r.len() != widths.len() || r.iter().zip(widths).any(|(&x, &w)| x > maximum(w)))
        || labels.iter().any(|&v| v > maximum(output_width))
    {
        return Err("invalid unsigned representation observations".into());
    }
    let mut answers = Vec::new();
    let mut model = construct(rows, widths, labels, output_width, &mut |row| {
        if answers.len() >= 65536 {
            return Err("numeric discovery exceeded the additional teacher query budget".into());
        }
        let y = teacher(row)?;
        if y > maximum(output_width) {
            return Err("intervention exceeded the result type".into());
        }
        answers.push(y);
        Ok(i128::from(y))
    })?;
    // Replay the deterministic interventions using only the new model.
    // Comparing every response in order avoids retaining a second huge
    // observation matrix or making any further teacher calls.
    let mut replay = answers.iter();
    let again = construct(rows, widths, labels, output_width, &mut |row| {
        let y = model
            .predict(row)
            .ok_or("invalid numeric prediction on intervention")?;
        if replay.next() != Some(&y) {
            return Err("numeric model disagrees with a training intervention".into());
        }
        Ok(i128::from(y))
    })?;
    if replay.next().is_some() || again != model {
        return Err("numeric intervention trace changed during replay".into());
    }
    model.queries = answers.len();
    Ok(model)
}
