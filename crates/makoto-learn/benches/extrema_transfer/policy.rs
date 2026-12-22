//! Matched native-value policies for the multiscale benchmarks.
use makoto_learn::extrema::{
    series::{
        multiscale::{Model, RowModel},
        Goal, Plan, Strategy,
    },
    Direction,
};

#[derive(Clone, Copy)]
pub enum Policy {
    Refined,
    Time(Model, u32),
    Rows(RowModel),
}

impl Policy {
    pub fn schedule(self, timed: bool) -> String {
        match self {
            Self::Refined if timed => "6/8-0ms".into(),
            Self::Refined => "6/8-1rows".into(),
            Self::Time(m, _) => format!("{}/8-{}ms", m.pilot_eighths(), m.start_ms()),
            Self::Rows(m) => format!("{}/8-{}rows", m.pilot_eighths(), m.start_rows()),
        }
    }

    pub fn probe(
        self,
        len: usize,
        direction: Direction,
        budget: usize,
        seed: u64,
        read: &mut dyn FnMut(usize) -> f64,
    ) {
        let observe = |i| Ok(((), read(i)));
        let report = match self {
            Self::Refined => {
                let mut plan = Plan::new(direction, budget, Goal::Best);
                plan.seed = Some(seed);
                plan.strategy = Strategy::Refined {
                    uniform_budget: budget - budget / 4,
                };
                plan.search(len, observe)
            }
            Self::Time(m, hz) => m.search(len, hz, Some(seed), observe),
            Self::Rows(m) => m.search(len, Some(seed), observe),
        }
        .unwrap();
        assert_eq!(report.calls, budget);
    }
}
