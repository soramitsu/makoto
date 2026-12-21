//! Learn a low-count threshold, then distinguish one dark tick from a sustained dip.
use makoto_learn::extrema::{
    calibrate, excursions, histogram, windows, Direction, Histogram, WindowExtrema,
};

#[path = "extrema/recordings.rs"]
mod recordings;

fn light_curve(seed: u64) -> Vec<u16> {
    recordings::suite(4096, seed)
        .into_iter()
        .find(|r| r.name == "transit")
        .unwrap()
        .counts
}

fn frequencies(row: &[u16]) -> Result<Histogram, String> {
    histogram(row.len(), |t| Ok(row[t]))
}

fn main() -> Result<(), String> {
    let training = [1, 2, 3].map(light_curve);
    let histograms = training
        .iter()
        .map(|row| frequencies(row))
        .collect::<Result<Vec<_>, _>>()?;
    let rule = calibrate(Direction::Min, &histograms, 512, 0.95)?;

    let test = light_curve(42);
    let read = |t: usize| Ok(test[t]);
    let mut policy = rule.policy();
    policy.seed = Some(17);
    let hit = policy.search(test.len(), read)?;
    println!(
        "Threshold <= {}, hit {:?} in {} reads, best {} at tick {}",
        rule.threshold,
        hit.threshold_hit.unwrap(),
        hit.calls,
        hit.best.count,
        hit.best.time
    );

    // Each full scan below is separate from the budgeted search.
    let validation = rule.evaluate(&frequencies(&test)?)?;
    println!(
        "Held-out hit probability {:.3}, expected reads {:.1}",
        validation.hit_probability, validation.expected_calls
    );

    // A single low count does not tell us how long the signal stayed low.
    excursions(test.len(), rule.direction, rule.threshold, read, |dip| {
        if dip.times.len() >= 5 {
            println!(
                "Dip at tick {} for {} ticks, low {}, deficit {} count-ticks",
                dip.times.start,
                dip.times.len(),
                dip.best.count,
                dip.excess
            );
        }
    })?;

    // Minimize the highest count in any five consecutive ticks.
    let mut darkest: Option<WindowExtrema> = None;
    windows(test.len(), 5, read, |w| {
        if darkest.is_none_or(|best| w.max.count < best.max.count) {
            darkest = Some(w);
        }
    })?;
    let dip = darkest.unwrap();
    println!(
        "Darkest five ticks {}..={}, counts {}..={} ({} sequential reads)",
        dip.start,
        dip.start + 4,
        dip.min.count,
        dip.max.count,
        test.len()
    );
    Ok(())
}
