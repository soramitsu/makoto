//! Directional proof requests. Replay either checks internal consistency
//! alone or validates against a policy supplied by the consumer.
use super::{bind, options, FnId, Json, Program};
use makoto_core::refinement::{self, DeadlineGoal, Laws, Metric, Mode, ResourceModel};
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    mode: Option<String>,
    predicates: Vec<String>,
    metrics: Vec<Metric>,
    deadline: Option<u64>,
    states: Vec<(usize, String)>,
    via: Vec<String>,
    laws: Option<Laws>,
    deadline_policy: Option<DeadlineGoal>,
    resources: Option<ResourceModel>,
    use_contracts: bool,
    #[serde(skip)]
    expected_policy: Option<String>,
}

impl Request {
    pub(super) fn option(&mut self, key: &str, value: &str) -> Result<(), String> {
        match key {
            "--prove-refinement" if self.mode.is_none() => self.mode = Some(value.to_owned()),
            "--predicate" => self.predicates.push(options::qualified(value)?.to_string()),
            "--state-predicate" => {
                let (index, name) = value
                    .split_once('=')
                    .ok_or("expected --state-predicate INDEX=MODULE::FN")?;
                self.states.push((
                    index.parse().map_err(|_| "invalid parameter index")?,
                    options::qualified(name)?.to_string(),
                ));
            }
            "--via" => self.via.push(options::qualified(value)?.to_string()),
            "--use-contracts" if !self.use_contracts => self.use_contracts = true,
            "--expect-policy" if self.expected_policy.is_none() => {
                let hex = value.strip_prefix("sha256:").unwrap_or(value);
                if hex.len() != 64 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
                    return Err("expected 64 hex digits for --expect-policy".into());
                }
                self.expected_policy = Some(hex.to_ascii_lowercase());
            }
            "--resources" if self.resources.is_none() => {
                self.resources = Some(
                    serde_json::from_slice(&super::read(Path::new(value), 1024 * 1024)?)
                        .map_err(|e| format!("invalid resource model: {e}"))?,
                );
            }
            "--laws" if self.laws.is_none() => {
                self.laws = Some(match value {
                    "preorder" => Laws::Preorder,
                    "total-preorder" => Laws::TotalPreorder,
                    "partial-order" => Laws::PartialOrder,
                    "total-order" => Laws::TotalOrder,
                    _ => {
                        return Err(
                            "expected --laws preorder|total-preorder|partial-order|total-order"
                                .into(),
                        )
                    }
                })
            }
            "--deadline-policy" if self.deadline_policy.is_none() => {
                self.deadline_policy = Some(match value {
                    "meet" => DeadlineGoal::Meet,
                    "improve" => DeadlineGoal::Improve,
                    _ => return Err("expected --deadline-policy meet|improve".into()),
                })
            }
            "--metric" => self.metrics.push(match value {
                "steps" => Metric::Steps,
                "writes" => Metric::Writes,
                "branches" => Metric::Branches,
                "nanoseconds" => Metric::Nanoseconds,
                "memory_bytes" => Metric::MemoryBytes,
                "allocations" => Metric::Allocations,
                "io_bytes" => Metric::IoBytes,
                _ => return Err("unknown refinement metric".into()),
            }),
            "--deadline" if self.deadline.is_none() => {
                self.deadline = Some(
                    value
                        .parse()
                        .map_err(|_| "expected a positive Core step deadline")?,
                )
            }
            _ => return Err(format!("unexpected or repeated refinement option {key}")),
        }
        Ok(())
    }

    pub(super) fn requested(&self) -> bool {
        self != &Self::default()
    }

    pub(super) fn validate(&mut self) -> Result<(), String> {
        if self.deadline == Some(0) || (self.deadline_policy.is_some() && self.deadline.is_none()) {
            return Err("expected a positive --deadline".into());
        }
        if self.mode.as_deref() == Some("cost") && self.metrics.is_empty() {
            self.metrics.push(Metric::Steps);
        }
        match (self.mode.as_deref(),self.predicates.len(),self.metrics.len()){
            (Some("behavioral"|"strict"),n @ 0..=1,0) if n+self.states.len()>0=>Ok(()),
            (Some("cost"),0,1)=>Ok(()),
            (Some("timed"),0..=1,0) if self.deadline.is_some()=>Ok(()),
            (Some("pareto"),p,m) if p+m+self.states.len()>=2=>Ok(()),
            _=>Err("expected behavioral or strict with a result or state predicate, cost with an optional metric, timed with a deadline, or pareto with at least two objectives".into())
        }
    }

    pub(super) fn recorded(proof: &Json, args: &[String]) -> Result<Self, String> {
        let mut recorded: Self = serde_json::from_value(proof["request"].clone())
            .map_err(|_| "invalid or obsolete refinement request, regenerate with the v2 prover")?;
        recorded.validate()?;
        let mut expected = Self::default();
        let mut args = args.iter();
        while let Some(key) = args.next() {
            let value = if key == "--use-contracts" {
                ""
            } else {
                args.next()
                    .ok_or_else(|| format!("missing value for {key}"))?
            };
            expected.option(key, value)?;
        }
        let pin = expected.expected_policy.take();
        if expected.requested() {
            expected.validate()?;
            if expected != recorded {
                return Err("recorded refinement objectives differ from the request".into());
            }
            if pin.is_none()
                && (!expected.predicates.is_empty()
                    || !expected.states.is_empty()
                    || expected.use_contracts
                    || !expected.via.is_empty())
            {
                return Err(
                    "names alone do not identify a trusted policy, supply --expect-policy HEX"
                        .into(),
                );
            }
        }
        recorded.expected_policy = pin;
        Ok(recorded)
    }

    pub(super) fn check(&self, p: &Program, a: FnId, b: FnId) -> Result<Json, String> {
        let resolve = |name: &String| -> Result<FnId, String> {
            let q = options::qualified(name)?;
            let i = p
                .fns
                .iter()
                .position(|f| f.name == q)
                .ok_or_else(|| format!("unknown refinement function `{q}`"))?;
            Ok(FnId(i as u32))
        };
        let ids = self
            .predicates
            .iter()
            .map(resolve)
            .collect::<Result<Vec<_>, _>>()?;
        let mut config = refinement::Options {
            states: self
                .states
                .iter()
                .map(|(i, f)| Ok((*i, resolve(f)?)))
                .collect::<Result<_, String>>()?,
            via: self.via.iter().map(resolve).collect::<Result<_, _>>()?,
            deadline_goal: self.deadline_policy.unwrap_or_default(),
            deadline: self.deadline,
            laws: self.laws.unwrap_or_default(),
            resources: self.resources.clone(),
            expected_policy: self.expected_policy.clone(),
            use_contracts: self.use_contracts,
        };
        let mode = match (
            self.mode.as_deref(),
            ids.as_slice(),
            self.metrics.as_slice(),
        ) {
            (Some("behavioral"), [id], []) => Mode::Behavioral(*id),
            (Some("strict"), [id], []) => Mode::Strict(*id),
            (Some("behavioral"), [], []) => Mode::BehavioralState,
            (Some("strict"), [], []) => Mode::StrictState,
            (Some("cost"), [], [metric]) => Mode::Cost(*metric),
            (Some("timed"), _, []) if ids.len() <= 1 => Mode::Timed {
                deadline: config.deadline.take().ok_or("missing deadline")?,
                predicate: ids.first().copied(),
            },
            (Some("pareto"), predicates, metrics) => Mode::Pareto {
                predicates,
                metrics,
            },
            _ => return Err("invalid refinement request".into()),
        };
        let mut proof = bind(p, a, b, refinement::prove_with(p, a, b, mode, &config)?)?;
        proof["request"] = serde_json::to_value(self).map_err(|e| e.to_string())?;
        Ok(proof)
    }

    pub(super) fn pinned(&self) -> bool {
        self.expected_policy.is_some()
    }
}

pub(super) fn description(proof: &Json) -> String {
    let mode = proof["mode"].as_str().unwrap_or_default();
    let scope = proof["scope"].as_str().unwrap_or_default();
    let names = |field: &str| {
        proof[field]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Json::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut s = format!("Proved {scope} ({mode} refinement).");
    let predicates = names("predicates");
    if !predicates.is_empty() {
        s.push_str(&format!(" Checked {predicates}."));
    }
    if let Some(limit) = proof["deadline"].as_u64() {
        s.push_str(&format!(" The deadline is {limit} Core entry steps."));
    }
    let metrics = names("metrics");
    if !metrics.is_empty() {
        s.push_str(&format!(" Counted {metrics} in the entry bodies."));
    }
    if !proof["resources"].is_null() {
        s.push_str(" Resource bounds depend on the declared target costs.");
    }
    s.push_str(&format!(
        " Policy digest {}.",
        proof["policy_digest"].as_str().unwrap_or_default()
    ));
    s
}
