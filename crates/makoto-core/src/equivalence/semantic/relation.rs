//! Check one direction under every paired return guard. A strict witness
//! must work for the same entry input regardless of opaque helper replies.
use super::{execute, predicate, witness, Bit, Checker, Frame, Scope, Value, ONE, ZERO};
use crate::{
    refinement::{DeadlineGoal, Metric, Plan, Predicate, Resources},
    Callee, FnId, ParamMode, Program, StmtKind,
};
use serde::Serialize;
use serde_json::{json, Value as Json};

#[derive(Default, Clone, Copy, Serialize)]
pub(super) struct Costs {
    steps: u64,
    branches: u64,
    writes: u64,
    #[serde(flatten)]
    resource: Resources,
}

impl Costs {
    pub(super) fn record(&mut self, stmt: &StmtKind) {
        match stmt {
            StmtKind::Ghost(_) => return,
            StmtKind::If { .. } | StmtKind::Switch { .. } | StmtKind::While { .. } => {
                self.branches += 1
            }
            StmtKind::Assign { .. } => self.writes += 1,
            _ => (),
        }
        self.steps += 1;
    }

    fn add(&mut self, cost: Resources) -> Option<()> {
        let r = &mut self.resource;
        r.nanoseconds = r.nanoseconds.checked_add(cost.nanoseconds)?;
        r.allocations = r.allocations.checked_add(cost.allocations)?;
        r.memory_bytes = r.memory_bytes.checked_add(cost.memory_bytes)?;
        r.io_bytes = r.io_bytes.checked_add(cost.io_bytes)?;
        Some(())
    }

    pub(super) fn charge(
        &mut self,
        p: &Program,
        stmt: &StmtKind,
        relation: &mut Option<Relation<'_>>,
    ) -> Option<()> {
        self.record(stmt);
        if matches!(stmt, StmtKind::Ghost(_)) {
            return Some(());
        }
        let Some(order) = relation else {
            return Some(());
        };
        let Some(model) = &order.plan.resources else {
            return Some(());
        };
        let mut cost = self.add(model.statement);
        if let StmtKind::Call { callee, .. } = stmt {
            let Callee::Fn(id) = callee;
            let name = p.func(*id).name.to_string();
            let Some(call) = model.calls.get(&name) else {
                order.violation = Some(format!("missing resource costs for {name}"));
                return None;
            };
            cost = cost.and_then(|()| self.add(*call));
        }
        if cost.is_none() {
            order.violation = Some("resource counter overflow".into());
        }
        cost
    }

    pub(super) fn get(&self, metric: Metric) -> u64 {
        match metric {
            Metric::Steps => self.steps,
            Metric::Branches => self.branches,
            Metric::Writes => self.writes,
            Metric::Nanoseconds => self.resource.nanoseconds,
            Metric::MemoryBytes => self.resource.memory_bytes,
            Metric::Allocations => self.resource.allocations,
            Metric::IoBytes => self.resource.io_bytes,
        }
    }

    fn include(&mut self, other: Self) {
        self.steps = self.steps.max(other.steps);
        self.branches = self.branches.max(other.branches);
        self.writes = self.writes.max(other.writes);
        let (r, v) = (&mut self.resource, other.resource);
        r.nanoseconds = r.nanoseconds.max(v.nanoseconds);
        r.memory_bytes = r.memory_bytes.max(v.memory_bytes);
        r.allocations = r.allocations.max(v.allocations);
        r.io_bytes = r.io_bytes.max(v.io_bytes);
    }
}

pub(super) struct Relation<'a> {
    pub(super) plan: &'a Plan,
    entries: [FnId; 2],
    pub(super) inputs: Vec<Value>,
    covered: Bit,
    improved: Bit,
    recovered: Bit,
    maximum: [Costs; 2],
    violation: Option<String>,
}

impl Relation<'_> {
    pub(super) fn exclude_summary(&mut self, cx: &mut Checker, impossible: Bit) -> Option<()> {
        self.covered = cx.bdd.or(self.covered, impossible)?;
        self.improved = cx.bdd.or(self.improved, impossible)?;
        Some(())
    }

    fn reject<T>(&mut self, cx: &mut Checker, bad: Bit, message: String) -> Option<T> {
        self.violation = Some(message + &witness::explain(cx, bad, &self.inputs));
        None
    }

    fn check_pair(
        &mut self,
        cx: &mut Checker,
        p: &Program,
        live: Bit,
        values: &[Value; 2],
        pred: Option<&Predicate>,
        label: &str,
    ) -> Option<Bit> {
        let Some(relation) = pred else {
            let accepted = cx.equal_guard(live, &values[0], &values[1])?;
            if accepted != live {
                let bad = cx.bdd.xor(live, accepted)?;
                return self.reject(cx, bad, format!("{label} differs"));
            }
            return Some(ZERO);
        };
        let mut args = if relation.with_inputs {
            cx.charge(self.inputs.len())?;
            self.inputs.clone()
        } else {
            vec![]
        };
        let first = args.len();
        args.extend_from_slice(values);
        let accepted = predicate::evaluate(cx, p, relation.id, live, &args)?;
        if accepted != live {
            let bad = cx.bdd.xor(live, accepted)?;
            return self.reject(
                cx,
                bad,
                format!("{} rejects the {label} pair", p.func(relation.id).name),
            );
        }
        if self.plan.strict {
            args.swap(first, first + 1);
            let reverse = predicate::evaluate(cx, p, relation.id, live, &args)?;
            return cx.bdd.xor(live, reverse);
        }
        Some(ZERO)
    }

    pub(super) fn compare(
        &mut self,
        cx: &mut Checker,
        p: &Program,
        live: Bit,
        values: [Value; 2],
        [old, new]: [Costs; 2],
        frames: [&Frame<'_>; 2],
    ) -> Option<()> {
        let plan = self.plan;
        if let Some(limit) = plan.deadline {
            if new.steps > limit {
                return self.reject(
                    cx,
                    live,
                    format!(
                        "candidate needs {} Core steps, deadline is {limit} (original {})",
                        new.steps, old.steps
                    ),
                );
            }
            if old.steps > limit {
                self.recovered = cx.bdd.or(self.recovered, live)?;
            }
        }
        if let Some(model) = &plan.resources {
            let limits = &model.limits;
            for (metric, limit) in [
                (Metric::Nanoseconds, limits.nanoseconds),
                (Metric::MemoryBytes, limits.memory_bytes),
                (Metric::Allocations, limits.allocations),
                (Metric::IoBytes, limits.io_bytes),
            ] {
                if let Some(max) = limit {
                    let actual = new.get(metric);
                    if actual > max {
                        return self.reject(
                            cx,
                            live,
                            format!("candidate {metric:?} cost {actual} exceeds {max}"),
                        );
                    }
                }
            }
        }
        let mut gain = ZERO;
        for &metric in &plan.metrics {
            if new.get(metric) > old.get(metric) {
                return self.reject(
                    cx,
                    live,
                    format!(
                        "candidate increases {metric:?} from {} to {}",
                        old.get(metric),
                        new.get(metric)
                    ),
                );
            }
            if new.get(metric) < old.get(metric) {
                gain = live;
            }
        }
        if plan.predicates.is_empty() {
            self.check_pair(cx, p, live, &values, None, "result")?;
        }
        for rel in &plan.predicates {
            let better = self.check_pair(cx, p, live, &values, Some(rel), "result")?;
            gain = cx.bdd.or(gain, better)?;
        }
        let [a, b] = self.entries.map(|id| p.func(id));
        for (i, (x, y)) in a.params.iter().zip(&b.params).enumerate() {
            if x.mode != ParamMode::RefMut {
                continue;
            }
            let states = [
                frames[0].get(x.local)?.clone(),
                frames[1].get(y.local)?.clone(),
            ];
            let pred = plan.states.iter().find(|v| v.0 == i).map(|v| &v.1);
            let better = self.check_pair(
                cx,
                p,
                live,
                &states,
                pred,
                &format!("mutable parameter {i}"),
            )?;
            gain = cx.bdd.or(gain, better)?;
        }
        self.maximum[0].include(old);
        self.maximum[1].include(new);
        self.improved = cx.bdd.or(self.improved, gain)?;
        self.covered = cx.bdd.or(self.covered, live)?;
        Some(())
    }
}

pub(crate) fn prove_relation(p: &Program, a: FnId, b: FnId, plan: &Plan) -> Result<Json, String> {
    let mut relation = Some(Relation {
        plan,
        entries: [a, b],
        inputs: vec![],
        covered: ZERO,
        improved: ZERO,
        recovered: ZERO,
        maximum: [Costs::default(); 2],
        violation: None,
    });
    let result = execute(p, a, b, Scope::Full, &mut relation);
    let order = relation.expect("comparison initialized above");
    let mut cx = result.ok_or_else(|| {
        format!(
            "refinement unproved ({} → {}): {}",
            p.func(a).name,
            p.func(b).name,
            order
                .violation
                .as_deref()
                .unwrap_or("unsupported execution or the proof budget was exhausted")
        )
    })?;
    if order.covered != ONE {
        return Err("refinement unproved: incomplete return coverage".into());
    }
    let mut proof = json!({
        "input_coordinates":cx.stats.input_coordinates,"opaque_helpers":cx.stats.helpers,
        "matched_calls":cx.stats.calls,"return_paths":cx.stats.paths
    });
    if plan.use_contracts {
        proof["contract_digests"] = json!(cx.stats.contracts);
    }
    cx.stats.report_loops(&mut proof);
    for (required, guard, key) in [
        (plan.strict, order.improved, "strict_witness"),
        (
            plan.deadline_goal == DeadlineGoal::Improve,
            order.recovered,
            "deadline_witness",
        ),
    ] {
        if required {
            // One strict link suffices in a chain of non-regressions.
            // The caller checks the mandatory witnesses after all links.
            let Some(bits) = cx.bdd.entry_witness(guard, cx.stats.input_coordinates) else {
                continue;
            };
            proof[key] = json!({"encoding":"core-input-bits-v1","inputs":witness::values(&cx,&order.inputs,&bits),"set_bits":bits.into_iter().map(|(slot,bit,_)|[slot as usize,bit]).collect::<Vec<_>>()});
        }
    }
    if !plan.metrics.is_empty() || plan.deadline.is_some() || plan.resources.is_some() {
        proof["cost_model"] = json!(if plan.resources.is_some() {
            "conditional-target-costs-v1"
        } else {
            "core-entry-statements-v1"
        });
        if cx.stats.loops == 0 {
            let maximum = |c: Costs| {
                if plan.resources.is_some() {
                    json!(c)
                } else {
                    json!({"steps":c.steps,"writes":c.writes,"branches":c.branches})
                }
            };
            proof["teacher_maximum"] = maximum(order.maximum[0]);
            proof["candidate_maximum"] = maximum(order.maximum[1]);
        }
    }
    proof["decision_nodes"] = json!(cx.bdd.nodes());
    Ok(proof)
}
