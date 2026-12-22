//! Synthetic recordings in active channels per tick. The processes below
//! exercise search policies, without modeling any particular instrument.

#[derive(Debug, PartialEq)]
pub struct Recording {
    pub name: &'static str,
    pub counts: Vec<u16>,
    /// Guaranteed by the dynamics, never fitted to the observed differences.
    pub max_change: Option<u16>,
}

fn triangle(t: usize, period: usize) -> u16 {
    let phase = t % period;
    phase.min(period - phase) as u16
}

/// Generate in time order so increasing the length preserves every prefix.
/// Use at least 1,024 ticks to capture a complete transit cycle.
pub fn suite(len: usize, seed: u64) -> Vec<Recording> {
    let series = |name, max_change| Recording {
        name,
        counts: Vec::with_capacity(len),
        max_change,
    };
    let mut tides = series("tides", Some(2));
    let mut gates = series("gates", Some(1));
    let mut transit = series("transit", None);
    let mut bursts = series("bursts", None);
    let mut noise = series("noise", None);

    // Fixed integer generator (xorshift64*) independent of the search sampler.
    let mut state = (seed ^ 0x76c1_285a_7ed2_d845).max(1);
    let mut draw = || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    let fast = (draw() % 192) as usize;
    let slow = (draw() % 274) as usize;
    let drive = (draw() % 1024) as usize;
    let orbit = (draw() % 997) as usize;
    let mut open = 128;
    let mut onset = 0;
    let mut amplitude = 0;

    for t in 0..len {
        // A vertical level gauge. Each tide component moves by one
        // channel per tick, even at the wraparound.
        tides
            .counts
            .push(12 + triangle(t + fast, 192) + triangle(t + slow, 274));

        // A bank of gates under alternating drive. At each tick, replace
        // the state of one uniformly selected gate with a Bernoulli draw.
        let r = draw();
        let was_open = (r & 255) < u64::from(open);
        let threshold = if (t + drive) % 1024 < 512 { 56 } else { 200 };
        let now_open = ((r >> 8) & 255) < threshold;
        open = open - u16::from(was_open) + u16::from(now_open);
        gates.counts.push(open);

        // Light curve. An occultation dims a steady source for nine ticks
        // per orbit. Another 64 channels contribute fluctuating background.
        let dimming = match (t + orbit) % 997 {
            0 | 8 => 24,
            1 | 7 => 48,
            2..=6 => 72,
            _ => 0,
        };
        transit
            .counts
            .push(128 - dimming + draw().count_ones() as u16);

        // Particle detector. Each 512-tick block contains a pulse and
        // two weaker echoes, superposed on a noisy background.
        let tick = t % 512;
        if tick == 0 {
            onset = (draw() % 384) as usize;
            amplitude = 80 + (draw() % 40) as u16;
        }
        let pulse = if (onset..onset + 96).contains(&tick) {
            let age = (tick - onset) as u16;
            amplitude.saturating_sub(16 * (age / 32) + 4 * (age % 32))
        } else {
            0
        };
        bursts.counts.push(24 + pulse + draw().count_ones() as u16);

        // Null control. All 256 channels are fresh fair bits each tick.
        noise
            .counts
            .push((0..4).map(|_| draw().count_ones() as u16).sum());
    }
    vec![tides, gates, transit, bursts, noise]
}

#[cfg(test)]
mod tests {
    #[test]
    fn recordings_replay_including_shorter_prefixes() {
        for seed in [0, 42, u64::MAX] {
            let mut long = super::suite(4096, seed);
            for recording in &mut long {
                assert!(recording.counts.iter().all(|&c| c <= 256));
                if let Some(limit) = recording.max_change {
                    assert!(recording
                        .counts
                        .windows(2)
                        .all(|p| p[0].abs_diff(p[1]) <= limit));
                }
                recording.counts.truncate(1024);
            }
            assert_eq!(long, super::suite(1024, seed));
        }
    }

    #[test]
    fn rare_events_survive_background_noise() {
        let rows = super::suite(4096, 42);
        let counts = |name| &rows.iter().find(|r| r.name == name).unwrap().counts;
        for orbit in counts("transit").chunks_exact(997) {
            let dim = orbit.iter().filter(|&&c| c < 128).count();
            assert!((5..=9).contains(&dim));
        }
        for block in counts("bursts").chunks_exact(512) {
            assert!(block.iter().any(|&c| c >= 104));
            assert!(block.iter().filter(|&&c| c > 88).count() <= 96);
        }
    }
}
