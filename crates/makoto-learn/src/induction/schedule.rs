//! The orders share observations and work. Only one bank is live at a time.
use super::{
    search::{self, Grammar, OUT_OF_SPACE, OUT_OF_WORK},
    Example, Program, Ranking, Round, Stats,
};
use std::cmp::Reverse;

struct Track<'a> {
    grammar: Grammar,
    size: bool,
    witnesses: Vec<&'a Example>,
    rounds: Vec<Round>,
    // Prefer more matching answers, then less work to find the candidate.
    progress: (usize, Reverse<usize>),
    completed_at: usize,
}

impl<'a> Track<'a> {
    fn new(types: &[u32], output: u32, first: &'a Example, ranking: Ranking<'_>) -> Self {
        Self {
            grammar: Grammar::new(types, output, ranking),
            size: matches!(ranking, Ranking::Size),
            witnesses: vec![first],
            rounds: vec![],
            progress: (0, Reverse(usize::MAX)),
            completed_at: 0,
        }
    }

    fn advance(
        &mut self,
        types: &[u32],
        output: u32,
        data: &'a [Example],
        limit: usize,
        compare: bool,
        stats: &mut Stats,
    ) -> Result<Program, &'static str> {
        let mut fuel = limit;
        loop {
            let before = fuel;
            let attempt = search::solve(
                types,
                output,
                &self.witnesses,
                &mut fuel,
                &self.grammar,
                stats,
            );
            if self.size {
                stats.size_work += before - fuel;
            }
            let (code, round) = attempt?;
            self.rounds.push(round);
            let model = Program {
                code,
                queries: 0,
                rounds: vec![],
            };
            // Rebuild on the first separating witness to recover terms
            // previously merged with a different representative.
            let failure = data
                .iter()
                .position(|e| model.predict(&e.row) != Some(e.answer));
            let Some(i) = failure else {
                stats.selected_size = Some(self.size);
                return Ok(Program {
                    rounds: std::mem::take(&mut self.rounds),
                    ..model
                });
            };
            if self.witnesses.iter().any(|e| e.row == data[i].row) {
                return Err("inconsistent whole-value observations");
            }
            if compare {
                let panel = &data[..data.len().min(256)];
                let correct = if i >= panel.len() {
                    panel.len()
                } else {
                    i + panel[i + 1..]
                        .iter()
                        .filter(|e| model.predict(&e.row) == Some(e.answer))
                        .count()
                };
                self.completed_at = limit - fuel;
                self.progress = self.progress.max((correct, Reverse(self.completed_at)));
            }
            self.witnesses.push(&data[i]);
        }
    }
}

pub(super) fn fit(
    types: &[u32],
    output: u32,
    data: &[Example],
    ranking: Ranking<'_>,
    budget: usize,
    shifts: &[u32],
    stats: &mut Stats,
) -> Result<Program, &'static str> {
    stats.selected_size = None;
    let remaining = budget - stats.work;
    let mut primary = Track::new(types, output, &data[0], ranking);
    match ranking {
        Ranking::Size => primary.advance(types, output, data, remaining, false, stats),
        Ranking::Learned(_) => {
            match primary.advance(
                types,
                output,
                data,
                remaining - remaining.div_ceil(4),
                false,
                stats,
            ) {
                Err(OUT_OF_WORK | OUT_OF_SPACE) => {
                    // Original learned policy reuses the same witnesses.
                    stats.fallbacks += 1;
                    primary.grammar = Grammar::new(types, output, Ranking::Size);
                    primary.size = true;
                    primary.advance(types, output, data, budget - stats.work, false, stats)
                }
                result => result,
            }
        }
        Ranking::Adaptive(_) => {
            // Give the learned order a short head start. Compare independent
            // refinements on harder tasks. Resume at the last completed round,
            // charging any restarted work to the same global budget.
            let pilot = (remaining / 8).min(1 << 16);
            if pilot == 0 {
                return primary.advance(types, output, data, remaining, false, stats);
            }
            let learned_full = match primary.advance(types, output, data, pilot, true, stats) {
                Err(OUT_OF_WORK) => false,
                Err(OUT_OF_SPACE) => true,
                result => return result,
            };
            let mut size = Track::new(types, output, &data[0], Ranking::Size);
            let size_full = match size.advance(types, output, data, pilot, true, stats) {
                Err(OUT_OF_WORK) => false,
                Err(OUT_OF_SPACE) => true,
                result => return result,
            };
            if size_full && learned_full {
                return Err(OUT_OF_SPACE);
            }
            // A copied field can be the best partial answer for both pilots.
            // Break exact ties by comparing their later refinement progress.
            let score = |t: &Track<'_>| (t.progress, t.rounds.len(), Reverse(t.completed_at));
            let choose_size = learned_full || (!size_full && score(&size) >= score(&primary));
            let (winner, other) = if choose_size {
                (&mut size, &mut primary)
            } else {
                (&mut primary, &mut size)
            };
            // Only pay for inverse lookups on hard problems. Keep the
            // pilots and fixed rankings on their ordinary traversal.
            for track in [&mut *winner, &mut *other] {
                track.grammar.residuals = true;
                track.grammar.shift_seeds.extend_from_slice(shifts);
            }
            match winner.advance(types, output, data, budget - stats.work, false, stats) {
                Err(OUT_OF_SPACE) if !size_full && !learned_full => {
                    stats.fallbacks += 1;
                    other.advance(types, output, data, budget - stats.work, false, stats)
                }
                result => result,
            }
        }
    }
}
