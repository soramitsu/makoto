//! Measurements that no model asked for.

use super::joint::{Block, Path, BLOCK};
use super::*;

// Leaps that a guide compares for each one it proposes.
const CHOICES: usize = 16;

impl Run<'_> {
    // Measure a point no model asked for, then descend briefly from it.
    pub(super) fn wander(&mut self, blocks: &mut [Block], round: usize) -> Step<()> {
        if self.axes.is_empty() {
            return Ok(());
        }
        let j = self.axes[round % self.axes.len()];
        let block = &mut blocks[round % self.axes.len() / BLOCK];
        let place = round % self.axes.len() % BLOCK;
        let mut own;
        let path = match &mut block.lines {
            Some(paths) => &mut paths[place],
            None => {
                own = self.axis(self.best, j);
                &mut own
            }
        };
        let (min, max) = self.limits(path);
        let mut t = self
            .leap(&mut path.line, round)
            .clamp(min.clone(), max.clone());
        // Let a guide replace every other leap if it predicts an improvement.
        let mut ranked = false;
        if round % 2 == 1 && self.search.guide.is_some() && self.doubt < PATIENCE {
            let best = self.input(self.best).to_vec();
            let mut low = self.consult(&best);
            let mut other = t.clone();
            for _ in 0..CHOICES {
                if path.line.at(&other).is_none() {
                    let y = self.consult(&path.at(&other));
                    if y.is_some() && (low.is_none() || y < low) {
                        (low, t) = (y, other);
                        ranked = true;
                    }
                }
                std::mem::swap(&mut self.rng, &mut self.spare);
                other = self
                    .leap(&mut path.line, round)
                    .clamp(min.clone(), max.clone());
                std::mem::swap(&mut self.rng, &mut self.spare);
            }
        }
        if path.line.at(&t).is_some() {
            return Ok(());
        }
        let best = self.best;
        self.hop(path, t, ranked)?;
        if ranked {
            self.doubt = if self.best == best { self.doubt + 1 } else { 0 };
        }
        Ok(())
    }

    // A distance to explore from the origin of a line.
    fn leap(&mut self, line: &mut Line, round: usize) -> BigInt {
        let up = self.word() & 1 == 0;
        let turn = |t: BigInt| if up { t } else { -t };
        // Every eighth leap doubles the explored distance.
        let far = line.knots.iter().map(|k| k.t.bits()).max().unwrap_or(0);
        if round % 8 == 7 {
            return turn(BigInt::one() << (far + 1));
        }
        let wells = &mut line.wells;
        wells.sort_by(|a, b| a.y.cmp(&b.y));
        wells.dedup_by(|a, b| a.t == b.t);
        wells.truncate(6);
        // Separate wells tend to repeat at similar distances. Otherwise
        // borrow a scale from the measurements that led here.
        let from = if wells.len() > 1 && self.word() & 1 == 0 {
            let n = wells.len() as u64;
            let (a, b) = (self.word() % n, self.word() % n);
            &wells[a as usize].t - &wells[b as usize].t
        } else {
            let i = self.word() % line.knots.len() as u64;
            line.knots[i as usize].t.clone()
        };
        let mut t = turn(from.abs());
        if self.word() & 1 == 0 {
            t = (t * (self.word() % 448 + 64)) >> 8;
        }
        // Shorter leaps stay on the level that surrounds the origin.
        let low = &line.lowest().y;
        let level = line
            .knots
            .iter()
            .filter(|k| k.y != *low && k.t.is_positive() == up);
        let near = level.map(|k| k.t.bits()).min().unwrap_or(1);
        if t.bits() + 4 < near {
            let bits = near.saturating_sub(4) + self.word() % (far + 5 - near.min(far)).max(1);
            t = turn((BigInt::from(self.word() % 256 + 256) << bits) >> 9);
        }
        t
    }

    fn hop(&mut self, path: &mut Path, t: BigInt, ranked: bool) -> Step<()> {
        let level = self.value(self.best) - 1u8;
        let x = path.at(&t);
        let i = if ranked {
            self.suggest(x)?
        } else {
            self.probe(x)?
        };
        path.line.record(t.clone(), self.value(i).clone());
        let mut hop = Path {
            base: self.input(i).to_vec(),
            dir: path.dir.clone(),
            line: Line::new(vec![Knot {
                t: BigInt::zero(),
                y: self.value(i).clone(),
            }])
            .toward(level),
        };
        for k in 0..8 {
            if k == 2 && hop.line.is_flat() {
                break;
            }
            let (min, max) = self.limits(&hop);
            let Some(u) = hop.line.next(&min, &max) else {
                break;
            };
            let i = self.probe(hop.at(&u))?;
            path.line.record(&t + &u, self.value(i).clone());
            hop.line.record(u, self.value(i).clone());
        }
        let low = hop.line.lowest();
        path.line.wells.push(Knot {
            t: t + &low.t,
            y: low.y.clone(),
        });
        Ok(())
    }
}
