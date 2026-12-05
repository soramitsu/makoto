// The real serde-derived certificate, digest, canonical JSON encoder and
// complete check/replay functions are inserted by evidence_decoder.py.
// Regeneration and the arithmetic call below are observed verifier boundaries.
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::Path;

mod ukehi {
    pub struct DefinitionBodies;
}
type Branches = Vec<Vec<Vec<i128>>>;
struct Obligation {
    id: String,
    goal: usize,
}
struct Obligations {
    list: Vec<Obligation>,
}
struct Name {
    digest: Digest,
}
struct Bundle {
    goal_names: Vec<Name>,
}
struct Generated {
    obligations: Obligations,
    bundle: Bundle,
}
#[derive(Debug)]
enum OpenReason {
    Rejected,
    Inconclusive,
}
enum Outcome {
    Accepted {
        evidence: Vec<u8>,
        digest: Digest,
        axioms: BTreeSet<String>,
        cached: bool,
    },
    Open(OpenReason),
}
fn open(reason: OpenReason, _: String) -> Outcome {
    Outcome::Open(reason)
}
enum ReplayError {
    Rejected(String),
    Inconclusive(String),
}
impl From<String> for ReplayError {
    fn from(s: String) -> Self {
        Self::Rejected(s)
    }
}
impl From<&str> for ReplayError {
    fn from(s: &str) -> Self {
        Self::Rejected(s.into())
    }
}
thread_local! { static CALLS: RefCell<Vec<String>> = const {RefCell::new(Vec::new())}; }
fn record(call: String) {
    CALLS.with(|xs| xs.borrow_mut().push(call));
}

mod audit_decoder {
    use super::*;
    // SCHEMA
    mod derivation {
        use super::*;
        // STEPS
        pub(super) fn replay(
            g: &usize,
            _: &ukehi::DefinitionBodies,
            steps: &[Step],
            n: usize,
        ) -> Result<Branches, String> {
            record(format!("tree({g},{},{n})", steps.len()));
            if steps.is_empty() {
                return Err("empty tree".into());
            }
            Ok(vec![vec![vec![*g as i128 + 3]]])
        }
    }
    mod abstraction {
        use super::*;
        pub(super) fn prepare(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("prepare({g})"));
            Ok(*g + 20)
        }
    }
    mod lower {
        use super::*;
        pub(super) fn replay_cuts(g: &usize, cuts: &[u32]) -> Result<Branches, String> {
            record(format!("cuts({g},{})", cuts.len()));
            Ok(vec![vec![vec![*g as i128]]])
        }
    }
    fn component_goals(
        t: Translation,
        g: &usize,
        _: &ukehi::DefinitionBodies,
    ) -> Result<Vec<usize>, String> {
        record(format!(
            "components({g},{})",
            serde_json::to_value(t).unwrap().as_str().unwrap()
        ));
        Ok(vec![g + 1, g + 2])
    }
    fn matrices(
        t: Translation,
        _: &ukehi::DefinitionBodies,
        g: &usize,
    ) -> Result<(Branches, Option<String>), String> {
        let selector = serde_json::to_value(t).unwrap();
        record(format!("leaf({g},{})", selector.as_str().unwrap()));
        if matches!(t, Translation::Direct) {
            return Ok((vec![vec![vec![*g as i128]]], None));
        }
        if matches!(t, Translation::Expanded) {
            return Ok((
                vec![vec![vec![*g as i128 + 1]], vec![vec![*g as i128 + 2]]],
                None,
            ));
        }
        if matches!(t, Translation::Thin) {
            return Ok((vec![], None));
        }
        Err("observer declined unrecognized leaf".into())
    }
    mod kernel {
        use super::*;
        pub(super) fn check(branch: &[Vec<i128>], weights: &[u64]) -> Result<bool, String> {
            let expected = branch[0][0] as u64;
            record(format!("kernel({expected},{weights:?})"));
            if weights == [999] {
                return Err("interpreter error".into());
            }
            Ok(weights == [expected])
        }
    }
    // CHECKERS
    pub(super) fn execute(index: usize, g: &Generated, bytes: &[u8]) -> Outcome {
        let runners: &[fn(
            &ukehi::DefinitionBodies,
            &Generated,
            Digest,
            usize,
            &[u8],
        ) -> Outcome] = &[/* RUNNERS */];
        runners[index](&ukehi::DefinitionBodies, g, Digest([0xab; 32]), 0, bytes)
    }
}
fn main() {
    let mut args = std::env::args().skip(1);
    let directory = args.next().unwrap();
    let variant = args.next().unwrap().parse().unwrap();
    let g = Generated {
        obligations: Obligations {
            list: vec![Obligation {
                id: "audit::λ".into(),
                goal: 17,
            }],
        },
        bundle: Bundle {
            goal_names: vec![Name {
                digest: Digest([0xcd; 32]),
            }],
        },
    };
    for name in args {
        let bytes = std::fs::read(Path::new(&directory).join(&name)).unwrap();
        let response = match audit_decoder::execute(variant, &g, &bytes) {
            Outcome::Accepted {
                evidence,
                digest: hash,
                axioms,
                cached,
            } => {
                assert!(
                    bytes == evidence
                        && hash == digest(DigestKind::Evidence, &bytes)
                        && axioms.is_empty()
                        && !cached
                );
                "accepted"
            }
            Outcome::Open(OpenReason::Inconclusive) => "inconclusive",
            Outcome::Open(OpenReason::Rejected) => "rejected",
        };
        let trace = CALLS.with(|calls| calls.take().join(";"));
        println!("{name}|{response}|{trace}");
    }
}
