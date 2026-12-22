//! Compare fixed-budget searches, or export the same five recordings with --csv.
use makoto_learn::extrema::{Claim, Direction, Policy, Target};

#[path = "extrema/recordings.rs"]
mod recordings;

fn main() -> Result<(), String> {
    let rows = recordings::suite(4096, 42);
    if std::env::args().nth(1).as_deref() == Some("--csv") {
        print!("tick");
        for row in &rows {
            print!(",{}", row.name);
        }
        println!();
        for t in 0..rows[0].counts.len() {
            print!("{t}");
            for row in &rows {
                print!(",{}", row.counts[t]);
            }
            println!();
        }
        return Ok(());
    }

    for row in rows {
        let len = row.counts.len();
        let read = |t: usize| Ok(row.counts[t]);
        let direction = if row.name == "transit" {
            Direction::Min
        } else {
            Direction::Max
        };
        // Give both searches 512 reads and the same initial random order.
        let mut policy = Policy::new(direction, 512, Target::Best);
        policy.seed = Some(0);
        let uniform = policy.search(len, read)?;

        // Switch to neighbors after the planned draws for a 1% rank.
        policy.target = Target::Rank {
            fraction: 0.01,
            confidence: 0.95,
        };
        let refined = policy.search_refined(len, policy.budget, read)?;
        let optimum = match direction {
            Direction::Max => row.counts.iter().max(),
            Direction::Min => row.counts.iter().min(),
        }
        .unwrap();
        println!(
            "{} {direction:?}   uniform {}   refined {} at tick {} ({} uniform + {} local)   exact {optimum}",
            row.name, uniform.best.count, refined.best.count, refined.best.time,
            refined.uniform_calls, refined.calls - refined.uniform_calls
        );

        if let Some(max_change) = row.max_change {
            let bounded = Policy::new(direction, len, Target::Bounded { max_change, gap: 1 })
                .search(len, read)?;
            if let Claim::Deterministic { gap } = bounded.claim {
                assert!(bounded.best.count.abs_diff(*optimum) <= gap);
                println!(
                    "  bounded {} in {} reads, certified gap {gap}",
                    bounded.best.count, bounded.calls
                );
            }
        }
    }
    Ok(())
}
