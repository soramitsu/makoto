//! Shared selection for proved mutable schedules and code generation settings.
use super::StateBench;
use serde_json::{json, Value as Json};

pub const OBJECTIVE: &str = "median paired teacher_ns / candidate_ns over all confirmation pairs";
pub const CONFIRMATIONS: usize = 9;

pub const SCREEN_BAND: f64 = 1.02;
const PRIMARY_BAND: f64 = 1.0025;
const TIE_BAND: f64 = 1.005;

// Synthesis retains the winning source snapshot. Tuning keeps the same source
// for every setting and only needs the attempt index.
pub struct Candidate<T> {
    pub index: usize,
    pub payload: T,
    pub bench: StateBench,
}

/// Call after proof and fixture checks. Byte-identical libraries share the
/// earliest representative's timings, never extra votes in confirmation.
pub fn screen<T>(
    pool: &mut Vec<Candidate<T>>,
    attempts: &[Json],
    bench: StateBench,
    payload: T,
) -> Result<(usize, Json), String> {
    if let Some(c) = pool.iter().find(|c| c.bench.artifact == bench.artifact) {
        return Ok((c.index, attempts[c.index]["native"].clone()));
    }
    let reference = pool.first().map_or(&bench, |c| &c.bench);
    let timing = bench.measure(reference)?;
    let index = attempts.len();
    pool.push(Candidate {
        index,
        payload,
        bench,
    });
    Ok((index, timing))
}

pub fn finalists<T>(pool: &[Candidate<T>], attempts: &[Json]) -> Vec<usize> {
    let scores: Vec<_> = pool
        .iter()
        .map(|c| {
            (
                c.index,
                attempts[c.index]["native"]["p05_ns"].as_f64().unwrap(),
            )
        })
        .collect();
    within(&scores, SCREEN_BAND)
}

// Keep all proposals in the band, in proposal order. Always compare to
// the global best, so a chain of near ties cannot widen the band.
fn within(scores: &[(usize, f64)], band: f64) -> Vec<usize> {
    let best = scores
        .iter()
        .map(|&(_, ns)| ns)
        .fold(f64::INFINITY, f64::min);
    scores
        .iter()
        .filter(|&&(_, ns)| ns <= best * band)
        .map(|&(i, _)| i)
        .collect()
}

pub fn confirm<T>(
    pool: &[Candidate<T>],
    indices: &[usize],
    attempts: &mut [Json],
    tie: bool,
) -> Result<Vec<(usize, f64)>, String> {
    let stage = if tie { "tie_break" } else { "confirmation" };
    let participants: Vec<_> = pool.iter().filter(|c| indices.contains(&c.index)).collect();
    let mut runs = vec![Vec::new(); participants.len()];
    for round in 0..CONFIRMATIONS {
        let reverse = round % 2 == 1;
        for j in 0..participants.len() {
            let k = if reverse {
                participants.len() - 1 - j
            } else {
                j
            };
            runs[k].push(participants[k].bench.sample(&pool[0].bench, reverse, tie)?);
        }
    }
    let mut scores = Vec::new();
    for (candidate, trials) in participants.into_iter().zip(runs) {
        let data = StateBench::summarize::<CONFIRMATIONS>(trials.try_into().unwrap());
        // Express time relative to the common teacher. Lower is better at
        // every stage, including the initial absolute latency screen.
        scores.push((
            candidate.index,
            1. / data["pooled_speedup"].as_f64().unwrap(),
        ));
        attempts[candidate.index][stage] = data;
    }
    Ok(scores)
}

pub fn select<T>(
    pool: &[Candidate<T>],
    finalists: &[usize],
    attempts: &mut [Json],
    tie_rows: usize,
    on_tie: impl FnOnce(usize),
) -> Result<(usize, Json), String> {
    let confirmed = confirm(pool, finalists, attempts, false)?;
    let band = if tie_rows > 0 { TIE_BAND } else { PRIMARY_BAND };
    let contenders = within(&confirmed, band);
    let index = if tie_rows > 0 && contenders.len() > 1 {
        on_tie(contenders.len());
        let extra = confirm(pool, &contenders, attempts, true)?;
        within(&extra, TIE_BAND)[0]
    } else {
        contenders[0]
    };
    let rule = json!({
        "method":"native-paired-v2","screen_runs":3,"finalists":finalists,
        "confirmation_runs":CONFIRMATIONS,"order":"alternating forward and reverse",
        "screen_band":SCREEN_BAND,"confirmation_band":band,"contenders":contenders,
        "tie_rows":tie_rows,"tie_runs":CONFIRMATIONS,"tie_band":TIE_BAND,
        "tie_break":"earliest representative within the final latency band"
    });
    Ok((index, rule))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bands_follow_timings_and_do_not_chain_near_ties() {
        let scores = [(8, 100.6), (5, 100.3), (2, 100.0), (1, 102.1)];
        assert_eq!(within(&scores, SCREEN_BAND), [8, 5, 2]);
        assert_eq!(within(&scores, TIE_BAND), [5, 2]);
        assert_eq!(within(&scores, PRIMARY_BAND), [2]);
        assert_eq!(within(&[(2, 104.), (5, 99.)], TIE_BAND), [5]);
    }
}
