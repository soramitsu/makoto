//! Look for an inconsistent prefix before splitting another Boolean gate.
//! A detected cycle merely emits that prefix as a normal witness obligation.
//! Replay still has to refute its actual rows in the Makoto kernel.
use super::lower::Formula;

#[derive(Clone, Copy)]
struct Edge {
    from: usize,
    to: usize,
    cost: i128,
}
pub(super) struct Differences(Vec<Option<Edge>>);

impl Differences {
    pub(super) fn new(formulas: &[Formula]) -> Self {
        Self(
            formulas
                .iter()
                .map(|f| {
                    let Formula::Nonnegative(row) = f else {
                        return None;
                    };
                    let (mut from, mut to) = (0, 0);
                    for (i, c) in row.iter().copied().enumerate().skip(1) {
                        match c {
                            0 => {}
                            1 if from == 0 => from = i,
                            -1 if to == 0 => to = i,
                            _ => return None,
                        }
                    }
                    Some(Edge {
                        from,
                        to,
                        cost: row[0],
                    })
                })
                .collect(),
        )
    }
    pub(super) fn conflicts(&self, rows: &[(usize, bool)], budget: &mut usize) -> bool {
        if rows.len() < 3 || *budget < rows.len() {
            return false;
        }
        let edges: Vec<_> = rows
            .iter()
            .filter_map(|(i, pos)| {
                let e = self.0[*i]?;
                Some(if *pos {
                    e
                } else {
                    Edge {
                        from: e.to,
                        to: e.from,
                        cost: -1 - e.cost,
                    }
                })
            })
            .collect();
        let Some(largest) = edges.iter().map(|e| e.from.max(e.to)).max() else {
            return false;
        };
        let mut dist = vec![0i128; largest + 1];
        for round in 0..dist.len() {
            let Some(next) = budget.checked_sub(edges.len()) else {
                return false;
            };
            *budget = next;
            let mut changed = false;
            for e in &edges {
                let Some(bound) = dist[e.from].checked_add(e.cost) else {
                    return false;
                };
                if bound < dist[e.to] {
                    dist[e.to] = bound;
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
            if round == largest {
                return true;
            }
        }
        false
    }
}
