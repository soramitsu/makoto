//! Read labels from a checked teacher or the ranks of a sorted data set.
//! A specification example only describes an allowed or forbidden outcome.
use super::benchmark::{self, Case};
use super::bit_tree::Wide;
use super::numeric::Numeric;
use super::options::{Sampling, Structure, Task};
use super::structured::Structured;
use super::warm_start::WarmStart;
use makoto_base::{digest, DigestKind};
use makoto_core::{ClauseOrigin, FnId, IntTy, ParamMode, Program, QName, Ty};
use makoto_interp::{Interpreter, Outcome, Run, Value};
use serde_json::{json, Value as Json};
use std::io::Read;
use std::path::Path;

/// Vector learners need local allocation to construct their owned result.
/// Keep the ordinary pure-call boundary for every other task. Inspect even
/// untaken branches, including callees with effect-free host intrinsics.
pub(super) fn teacher_digest(p: &Program, id: FnId) -> Option<String> {
    if super::rows::Rows::read(p, &p.func(id).ret).is_some() {
        makoto_core::vector_model_digest(p, id)
    } else {
        makoto_core::contract_model_digest(p, id)
    }
}

pub(super) fn learnable_closure(p: &Program, id: FnId) -> bool {
    makoto_core::pure_call_closure(p, id)
        || (super::rows::Rows::read(p, &p.func(id).ret).is_some()
            && makoto_core::vector_model_digest(p, id).is_some())
}

/// A function whose results can be observed. Measurement, evaluation and fitting report
/// what the checked program returned, so they need neither visibility nor a contract. A
/// statement about unobserved inputs still needs its own proof.
pub(super) fn measurable(p: &Program, name: &QName) -> Result<FnId, String> {
    let index = p
        .fns
        .iter()
        .position(|f| f.name == *name)
        .ok_or_else(|| format!("unknown function `{name}`"))?;
    let id = FnId(index as u32);
    if p.func(id).test || !learnable_closure(p, id) {
        return Err(format!("`{name}` must be total and pure"));
    }
    Ok(id)
}

pub(super) fn teacher(p: &Program, name: &QName) -> Result<FnId, String> {
    let index = p
        .fns
        .iter()
        .position(|f| f.name == *name)
        .ok_or_else(|| format!("unknown function `{name}`"))?;
    let id = FnId(index as u32);
    let f = p.func(id);
    if !f.public
        || f.test
        || !learnable_closure(p, id)
        || !f.ensures.iter().any(|c| c.origin == ClauseOrigin::SpecFile)
    {
        return Err(format!(
            "`{name}` must be public, total and pure with a sealed postcondition"
        ));
    }
    Ok(id)
}

pub(super) fn function(p: &Program, name: &QName, task: &Task) -> Result<FnId, String> {
    let id = teacher(p, name)?;
    if matches!(task, Task::Approx { .. }) {
        return Ok(id);
    }
    let f = p.func(id);
    let params: Vec<_> = f
        .params
        .iter()
        .map(|a| (a.mode, &f.locals[a.local.index()].ty))
        .collect();
    if params
        != [
            (ParamMode::Ref, &Ty::Slice(Box::new(Ty::Int(IntTy::U32)))),
            (ParamMode::Value, &Ty::Int(IntTy::U32)),
        ]
        || f.ret != Ty::Option(Box::new(Ty::Int(IntTy::Usize)))
    {
        return Err(format!(
            "ineligible signature for `{name}`, expected fn(&[u32], u32) -> Option<usize>"
        ));
    }
    Ok(id)
}

pub(super) enum Fit {
    Wide(Box<Wide>),
    Structured(Box<Structured>),
    Numeric(Box<Numeric>),
    WarmStart(Box<WarmStart>),
    Lookup {
        divisor: u32,
        keys: Vec<u32>,
        unique: usize,
        hits: usize,
        source: String,
    },
}

pub(super) fn clean_run(run: &Run) -> bool {
    run.contracts_ok()
        && run.unknown.is_empty()
        && run.conformance.is_empty()
        && run.dropped_records == 0
}

fn read_probe_values(path: &Path) -> Result<Vec<u64>, String> {
    const LIMIT: u64 = 4096;
    let mut bytes = vec![];
    std::fs::File::open(path)
        .and_then(|file| file.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read --probe-values {}: {e}", path.display()))?;
    if bytes.len() as u64 > LIMIT {
        return Err("--probe-values exceeds 4 KiB".into());
    }
    let values: Vec<u64> = serde_json::from_slice(&bytes)
        .map_err(|e| format!("--probe-values requires a JSON array of u64 values: {e}"))?;
    if !(1..=64).contains(&values.len())
        || values
            .iter()
            .enumerate()
            .any(|(i, x)| values[..i].contains(x))
    {
        return Err("--probe-values requires 1 to 64 distinct u64 values".into());
    }
    Ok(values)
}

fn lookup(path: &Path) -> Result<Fit, String> {
    const LIMIT: u64 = 1024 * 1024;
    let mut bytes = vec![];
    std::fs::File::open(path)
        .and_then(|file| file.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    if bytes.len() as u64 > LIMIT {
        return Err("--keys exceeds 1 MiB".into());
    }
    let keys: Vec<u32> = serde_json::from_slice(&bytes)
        .map_err(|e| format!("--keys requires a JSON array of u32 values: {e}"))?;
    if !(1..=65535).contains(&keys.len()) || !keys.is_sorted() {
        return Err("--keys requires 1 to 65535 non-decreasing u32 keys".into());
    }
    // Tied keys always take the fallback. Retain their space in the rank
    // sequence without letting them bias the learned divisor.
    let samples: Vec<_> = keys
        .iter()
        .enumerate()
        .filter(|&(i, x)| (i == 0 || keys[i - 1] != *x) && keys.get(i + 1) != Some(x))
        .map(|(i, &x)| (x, i))
        .collect();
    let divisor = makoto_learn::fit_stride(&samples)?;
    let hits = samples
        .iter()
        .filter(|&&(x, i)| (x / divisor) as usize == i)
        .count();
    Ok(Fit::Lookup {
        divisor,
        keys,
        unique: samples.len(),
        hits,
        source: digest(DigestKind::Source, &bytes).to_string(),
    })
}

impl Fit {
    pub(super) fn new(
        p: &Program,
        teacher: FnId,
        target: FnId,
        options: &super::Options,
    ) -> Result<Self, String> {
        let task = &options.task;
        if options.discover
            || options.learn_representation
            || options.induce
            || options.learn_memory
        {
            let Task::Approx {
                sampling: Sampling::Generated(n),
                ..
            } = task
            else {
                return Err("discovery requires generated samples".into());
            };
            let model = if options.learn_memory {
                Wide::memory(p, teacher, target, *n)?
            } else if options.induce {
                Wide::induce(
                    p,
                    teacher,
                    target,
                    *n,
                    options,
                    options
                        .probe_values
                        .as_deref()
                        .map(read_probe_values)
                        .transpose()?,
                )?
            } else if options.learn_representation {
                Wide::representation(p, teacher, target, *n)?
            } else {
                Wide::discover(p, teacher, target, *n)?
            };
            return Ok(Self::Wide(Box::new(model)));
        }
        match task {
            Task::Approx {
                structure: Structure::BitTree,
                sampling: Sampling::Generated(n),
                ..
            } => Ok(Self::Wide(Box::new(Wide::explicit(
                p, teacher, target, *n,
            )?))),
            Task::Approx { .. } => match Structured::train(p, teacher, target, task)? {
                Some(s) => Ok(Self::Structured(Box::new(s))),
                None => match Wide::automatic(p, teacher, target, options)? {
                    Some(wide) => Ok(Self::Wide(Box::new(wide))),
                    None => Ok(Self::Numeric(Box::new(Numeric::train(
                        p, teacher, target, task,
                    )?))),
                },
            },
            Task::Lookup(path) => lookup(path),
        }
    }
    pub(super) fn choices(&self, native: bool) -> Vec<Vec<usize>> {
        match self {
            Self::Numeric(n) => n.choices(),
            Self::WarmStart(w) => w.choices(),
            Self::Structured(s) => s.choices(native),
            Self::Wide(_) | Self::Lookup { .. } => vec![vec![]],
        }
    }
    pub(super) fn optimization(&self, choice: &[usize], native: bool) -> Option<&'static str> {
        match self {
            Self::Numeric(n) => n.optimization(choice),
            Self::Structured(s) if native => s.optimization(choice[0]),
            _ => None,
        }
    }
    pub(super) fn helper(&self, choice: &[usize]) -> Result<Option<String>, String> {
        match self {
            Self::WarmStart(w) => w.helper(choice).map(Some),
            Self::Structured(s) => Ok(s.helper(choice[0]).map(str::to_owned)),
            _ => Ok(None),
        }
    }

    pub(super) fn body(
        &self,
        params: &[makoto_syntax::ast::Param],
        teacher: &str,
        choice: &[usize],
        optimized: bool,
    ) -> Result<String, String> {
        match self {
            Self::Wide(b) => b.body(params),
            Self::Numeric(n) => n.body(params, choice, optimized),
            Self::WarmStart(w) => Ok(w.body(choice)),
            Self::Structured(s) => Ok(s.body(choice[0], optimized)),
            Self::Lookup { divisor, .. } => Ok(makoto_learn::lookup_body(
                &params[0].name.name,
                &params[1].name.name,
                teacher,
                *divisor,
            )),
        }
    }

    pub(super) fn model(&self, choice: &[usize]) -> Json {
        match self {
            Self::Wide(b) => b.model(),
            Self::Numeric(n) => n.model(choice),
            Self::WarmStart(w) => w.model(choice),
            Self::Structured(s) => s.model(choice[0]),
            Self::Lookup {
                divisor,
                unique,
                source,
                ..
            } => json!({
                "family":"guarded-rank", "divisor":divisor, "observations":unique, "keys_digest":source,
            }),
        }
    }

    // Build the same benchmark set for every proof-admitted proposal.
    // The expected values come from running the checked Core, independently
    // of the native compiler and of the fitter's integer evaluator.
    pub(super) fn measure(&self, p: &Program, teacher: FnId, target: FnId) -> Result<Json, String> {
        let args = match self {
            Self::Wide(_) => return Err("wide records use static selection".into()),
            Self::Numeric(n) => n.benchmark_inputs(),
            Self::WarmStart(w) => w.benchmark_inputs(),
            Self::Structured(s) => s.benchmark_inputs(),
            Self::Lookup { keys, .. } => {
                let data = &keys[..keys.len().min(32)];
                let slice = Value::Array(
                    data.iter()
                        .map(|&x| Value::int(x.into(), IntTy::U32))
                        .collect(),
                );
                data.iter()
                    .copied()
                    .chain([0, u32::MAX])
                    .map(|q| vec![slice.clone(), Value::int(q.into(), IntTy::U32)])
                    .collect()
            }
        };
        let batch: Vec<_> = args.into_iter().map(|args| (args, vec![])).collect();
        let interp = Interpreter::new(p)
            .map_err(|e| e.to_string())?
            .with_contract_checking(false);
        let execute = |id| {
            interp
                .run_function_batch(id, &batch)
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|run| {
                    if clean_run(&run) {
                        if let Outcome::Returned(v) = run.outcome {
                            return Ok(v);
                        }
                    }
                    Err(format!(
                        "{} failed on native benchmark input",
                        p.func(id).name
                    ))
                })
                .collect::<Result<Vec<_>, String>>()
        };
        // The teacher digest is checked in each new package. Reuse its
        // potentially expensive original observations for the same rows.
        let reference = match self {
            Self::WarmStart(w) => w.benchmark_results(p, teacher),
            _ => execute(teacher)?,
        };
        let expected = execute(target)?;
        let cases: Vec<_> = batch
            .into_iter()
            .zip(reference)
            .zip(expected)
            .map(|(((args, _), expected_teacher), expected_target)| Case {
                args,
                expected_teacher,
                expected_target,
            })
            .collect();
        benchmark::measure(
            p,
            teacher,
            target,
            &cases,
            matches!(self, Self::WarmStart(_)),
        )
    }

    pub(super) fn validate(
        &self,
        p: &Program,
        teacher: FnId,
        target: FnId,
        choice: &[usize],
    ) -> Result<Json, String> {
        match self {
            Self::Wide(b) => b.validate(p, teacher, target),
            Self::Numeric(n) => n.validate(p, target, choice),
            Self::WarmStart(w) => w.validate(p, target, choice),
            Self::Structured(s) => s.validate(p, target, choice[0]),
            Self::Lookup { keys, hits, .. } => {
                // Keep dynamic quantifiers bounded even for long training tables.
                // The full-table fit score is separate from these execution probes.
                let data = &keys[..keys.len().min(32)];
                let mut queries = data.to_vec();
                queries.extend([0, u32::MAX]);
                queries.sort_unstable();
                queries.dedup();
                let slice = Value::Array(
                    data.iter()
                        .map(|&x| Value::int(x.into(), IntTy::U32))
                        .collect(),
                );
                let inputs: Vec<_> = queries
                    .iter()
                    .map(|&q| {
                        (
                            vec![slice.clone(), Value::int(q.into(), IntTy::U32)],
                            vec![],
                        )
                    })
                    .collect();
                let interp = Interpreter::new(p).map_err(|e| e.to_string())?;
                let execute = |id| {
                    interp
                        .run_function_batch(id, &inputs)
                        .map_err(|e| e.to_string())
                };
                let reference = execute(teacher)?;
                let actual = execute(target)?;
                for ((a, b), q) in reference.iter().zip(&actual).zip(&queries) {
                    let valid = match &a.outcome {
                        Outcome::Returned(Value::Option(None)) => !data.contains(q),
                        Outcome::Returned(Value::Option(Some(i))) => {
                            matches!(**i, Value::Int(k, IntTy::Usize) if data.get(k as usize) == Some(q))
                        }
                        _ => false,
                    };
                    if !valid || a.outcome != b.outcome || !clean_run(a) || !clean_run(b) {
                        return Err(format!(
                            "lookup comparison failed for key {q} on the first {} entries",
                            data.len()
                        ));
                    }
                }
                Ok(
                    json!({"inputs":keys.len(), "direct_hits":hits, "probe_keys":data.len(),
                          "probe_queries":queries.len(), "teacher_steps":reference.iter().map(|r| r.steps).sum::<u64>(),
                          "candidate_steps":actual.iter().map(|r| r.steps).sum::<u64>()}),
                )
            }
        }
    }
}
