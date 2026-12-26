// The real serde-derived certificate, digest, canonical JSON encoder and
// complete check/replay functions are inserted by evidence_decoder.py.
// Regeneration and the arithmetic call below are observed verifier boundaries.
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::Path;

mod ukehi {
    pub(super) use super::Obligation;
    pub struct DefinitionBodies;
    // The Ukehi predicate and projection are trusted inputs to this dispatch
    // audit. Different goal numbers distinguish positive and negative cases.
    impl DefinitionBodies {
        pub fn contract_cases(&self, goal: &usize) -> bool {
            matches!(*goal, 18 | 20 | 2118)
        }
        pub fn contract_models(&self, goal: &usize) -> bool {
            matches!(*goal, 19 | 20 | 2119)
        }
    }
    // In goal 23, and in goal 24 after its preparation, a bound variable repeats an identity.
    pub fn repeats_identity(goal: &usize) -> bool {
        matches!(*goal, 23 | 124)
    }
    pub type Goal = usize;
    #[derive(Clone, Copy)]
    pub enum Rules { V1, V2 }
}
type Branches = Vec<Vec<Vec<i128>>>;
struct Obligation {
    id: String,
    goal: usize,
}
// Run the actual Ukehi erasure code on ordered marker lists. The two
// distinct ordinary markers catch accidental truncation or reordering.
// Goal numbers stand for complete input or erased statements at the
// remaining matrix boundaries.
mod projection {
    #[derive(Clone, PartialEq)]
    pub struct Hyp { origin: &'static str }
    #[derive(Clone, PartialEq)]
    pub struct Binder { source: &'static str }
    #[derive(Clone, PartialEq)]
    struct Goal { binders: Vec<Binder>, hyps: Vec<Hyp> }
    #[derive(Clone)]
    pub struct Obligation { goal: Goal }
    // PROJECTION
    fn symbolic_goal(g: usize) -> bool {
        matches!(g, 2118 | 2119 | 2121 | 2122)
    }
    pub fn input(g: usize) -> Obligation {
        let tags = if symbolic_goal(g) {
            vec![SYMBOLIC_MODEL, "first", SYMBOLIC_MODEL, "last"]
        } else {
            vec!["first", "last"]
        };
        Obligation { goal: Goal {
            binders: tags.iter().rev().map(|&source| Binder {source}).collect(),
            hyps: tags.iter().map(|&origin| Hyp {origin}).collect(),
        }}
    }
    pub fn number(g: usize, symbolic: bool) -> usize {
        let full = input(g);
        let selected = full.for_model_proof(symbolic);
        if selected.goal == full.goal {
            return g;
        }
        assert!(symbolic_goal(g) && selected.goal == input(g-2100).goal);
        g-2100
    }
}

impl Obligation {
    fn has_symbolic_models(&self) -> bool {
        projection::input(self.goal).has_symbolic_models()
    }
    fn for_model_proof(&self, symbolic: bool) -> Box<Self> {
        Box::new(Self {id: self.id.clone(), goal: projection::number(self.goal, symbolic)})
    }
}
struct Obligations {
    rules: ukehi::Rules,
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
    mod linear4 {
        use super::*;
        use ukehi::DefinitionBodies;
        type Goal = usize;
        type R<T> = Result<T, String>;
        // SYMBOLIC
        pub(super) fn prepare(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("prepare({g})"));
            if *g == 2122 {
                return Err("preparation declined".into());
            }
            Ok(*g + 100)
        }
        pub(super) fn prepare_contiguous(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("contiguous({g})"));
            Ok(*g + 200)
        }
        pub(super) fn prepare_push(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("push({g})"));
            Ok(*g + 300)
        }
        pub(super) fn prepare_host(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("host({g})"));
            Ok(*g + 400)
        }
        pub(super) fn prepare_crypto(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("crypto({g})"));
            Ok(*g + 1800)
        }
        pub(super) fn prepare_records(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("records({g})"));
            Ok(*g + 800)
        }
        pub(super) fn prepare_collections(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("finite({g})"));
            Ok(*g + 700)
        }
        pub(super) fn prepare_equality(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("equality({g})"));
            Ok(*g + 900)
        }
        pub(super) fn prepare_sequences(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("sequences({g})"));
            Ok(*g + 1000)
        }
        pub(super) fn prepare_contract_cases(g: &usize, defs: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("contracts({g})"));
            if !defs.contract_cases(g) {
                return Err("not a finite contract".into());
            }
            Ok(1918)
        }
        pub(super) fn prepare_contract_models(g: &usize, defs: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("models({g})"));
            if !defs.contract_models(g) {
                return Err("not a contract model".into());
            }
            Ok(2019)
        }
        pub(super) fn prepare_closed_store(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("closed_store({g})"));
            Ok(*g + 1100)
        }
        pub(super) fn prepare_record_paths(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("record_paths({g})"));
            Ok(*g + 1200)
        }
        pub(super) fn prepare_structural_wf(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("structural_wf({g})"));
            Ok(*g + 1300)
        }
        pub(super) fn prepare_fold_step(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("fold_step({g})"));
            Ok(*g + 1400)
        }
        pub(super) fn prepare_map_cancel(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("map_cancel({g})"));
            Ok(*g + 1500)
        }
        pub(super) fn prepare_map_updates(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("map_updates({g})"));
            Ok(*g + 1600)
        }
        pub(super) fn prepare_record_concat(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("record_concat({g})"));
            Ok(*g + 1700)
        }
        pub(super) fn prepare_vector_slice(g: &usize) -> Result<usize, String> {
            record(format!("vector_slice({g})"));
            Ok(*g + 2900)
        }
        pub(super) fn prepare_field_slice(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("field_slice({g})"));
            Ok(*g + 3000)
        }
        pub(super) fn prepare_joined_reads(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("joined_reads({g})"));
            Ok(*g + 2300)
        }
        pub(super) fn prepare_branch_reads(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("branch_reads({g})"));
            Ok(*g + 2400)
        }
        pub(super) fn prepare_frame_reads(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("frame_reads({g})"));
            Ok(*g + 2500)
        }
        pub(super) fn prepare_big_integers(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("big_integers({g})"));
            Ok(*g + 2600)
        }
        pub(super) fn prepare_signed_ranges(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("signed_ranges({g})"));
            Ok(*g + 2700)
        }
        pub(super) fn prepare_offset_frames(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("offset_frames({g})"));
            Ok(*g + 2800)
        }
        pub(super) fn prepare_guarded_data(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("data({g})"));
            Ok(*g + 600)
        }
        pub(super) fn prepare_constructor(g: &usize, _: &ukehi::DefinitionBodies) -> Result<usize, String> {
            record(format!("constructor({g})"));
            Ok(*g + 500)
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
        if matches!(t, Translation::Direct | Translation::LiftedProducts) {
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
    // SCOPE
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
    let mut g = Generated {
        obligations: Obligations {
            rules: ukehi::Rules::V1,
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
        g.obligations.rules = if name.starts_with("v4-") { ukehi::Rules::V2 } else { ukehi::Rules::V1 };
        // The two conflict controls have both a concrete predicate and
        // symbolic facts. Erasing the facts recovers goals 18 and 19.
        g.obligations.list[0].goal = if name == "v4-contracts-symbolic" {
            2118
        } else if name == "v4-models-symbolic" {
            2119
        } else if name.starts_with("v4-contracts") {
            18
        } else if name.starts_with("v4-models") {
            19
        } else if name == "v4-symbolic-declined" {
            2122
        } else if name.starts_with("v4-symbolic") {
            2121
        } else if name == "v4-scope-copied" {
            24
        } else if name.starts_with("v4-scope-") {
            23
        } else if name.starts_with("v4-both-") {
            20
        } else {
            17
        };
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
