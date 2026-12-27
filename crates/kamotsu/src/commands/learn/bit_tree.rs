//! Train only on anonymous, fixed-width coordinates and whole return values.
//! Field paths are for subsequent rendering and reporting, never split selection.
#[cfg(test)]
mod cases;

use super::{
    data::splitmix,
    fit::clean_run,
    numeric,
    options::{HiddenWidth, Order, OutputLength, Sampling, Structure, Task},
    shape::Shape,
};
use makoto_base::FileId;
use makoto_core::{FnId, IntTy, LocalOrigin, Program, Ty, TypeDef, TypeId};
use makoto_interp::{Interpreter, Outcome, Run, SpecValue, Value};
use makoto_learn::{
    bit_tree::{fit, Tree},
    discover::{self, Graph, Wire},
    induction, memory, representation,
    wide::{self, Model},
    Architecture, Objective,
};
use serde_json::{json, Value as Json};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

const TRAIN: u64 = 0x243f6a8885a308d3;
const RANDOM: u64 = 0x13198a2e03707344;
const BOUNDARY: u64 = 0xa4093822299f31d0;
type Call = (Vec<Value>, Vec<SpecValue>);

enum Method {
    Automatic(Objective),
    BitTree,
    Discover,
    Representation,
    Induce {
        order: Order,
        mode: induction::Counterexamples,
        probe_values: Option<Vec<u64>>,
        query_limit: usize,
    },
    Memory,
}

struct InductionReport {
    order: Order,
    mode: induction::Counterexamples,
    stats: induction::Stats,
    digest: Option<String>,
    probe_values_digest: Option<String>,
    query_limit: usize,
}

pub(super) struct Wide {
    layout: Layout,
    predictor: Model,
    search: Option<wide::Report>,
    induction: Option<InductionReport>,
    samples: usize,
}

#[derive(PartialEq)]
struct Layout {
    params: Vec<(String, Input)>,
    widths: Vec<u32>,
    // Tag column and exclusive end of its payload, including nested tags.
    options: Vec<(usize, usize)>,
    result: IntTy,
}

#[derive(PartialEq)]
enum Input {
    Scalar(usize, Option<IntTy>),
    Array(Vec<Input>),
    Record(TypeId, Vec<(String, Input)>),
    Optional(usize, Box<Input>),
}

/// Whether an unqualified exact search already belongs to the wide learner.
pub(super) fn applies(p: &Program, id: FnId) -> bool {
    Layout::new(p, id, id).is_ok()
}

impl Layout {
    fn new(p: &Program, teacher: FnId, target: FnId) -> Result<Self, String> {
        Shape::check_signature(p, teacher, target)?;
        let f = p.func(target);
        let Ty::Int(result @ (IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::U64)) = f.ret else {
            return Err("wide record learning needs a u8, u16, u32 or u64 return value".into());
        };
        let mut layout = Self {
            params: Vec::new(),
            widths: Vec::new(),
            options: Vec::new(),
            result,
        };
        for param in &f.params {
            let local = &f.locals[param.local.index()];
            let LocalOrigin::Source { name, .. } = &local.origin else {
                return Err("wide record learning needs named input parameters".into());
            };
            let input = layout.read(p, &local.ty, 0)?;
            layout.params.push((name.clone(), input));
        }
        Ok(layout)
    }

    fn check_budget(&self, samples: usize, packed: bool) -> Result<(), String> {
        // Bound the raw training matrix and the fitter's packed bit columns
        // before evaluating a potentially large number of teacher calls.
        let bits = self.widths.iter().sum::<u32>() as usize;
        if !(2..=65536).contains(&samples)
            || (packed && (bits > 131072 || bits > (1 << 23) / samples.div_ceil(64)))
            || self.widths.len() > (1 << 25) / samples
        {
            return Err(
                "wide record learning exceeds the input or sample budget; reduce --samples".into(),
            );
        }
        Ok(())
    }

    fn read(&mut self, p: &Program, ty: &Ty, depth: usize) -> Result<Input, String> {
        let i = self.widths.len();
        if i >= 131072 || depth > 32 {
            return Err(
                "wide record learning supports 131072 scalar columns and 32 levels of nesting"
                    .into(),
            );
        }
        match ty {
            Ty::Bool => {
                self.widths.push(1);
                Ok(Input::Scalar(i, None))
            }
            Ty::Int(t) if !t.signed() && !t.is_wide() => {
                self.widths.push(t.bits());
                Ok(Input::Scalar(i, Some(*t)))
            }
            Ty::Array(element, n) if *n != 0 => {
                let items = (0..*n)
                    .map(|_| self.read(p, element, depth + 1))
                    .collect::<Result<_, _>>()?;
                Ok(Input::Array(items))
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(record) = p.ty(*id) else {
                    unreachable!("checked record")
                };
                if !record.copy
                    || record.linear
                    || record.origin.is_some()
                    || record.fields.is_empty()
                {
                    return Err("wide record learning needs nonempty named Copy records".into());
                }
                let fields = record
                    .fields
                    .iter()
                    .map(|field| {
                        let input = self.read(p, &field.ty, depth + 1)?;
                        Ok((field.name.clone(), input))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(Input::Record(*id, fields))
            }
            Ty::Option(inner) => {
                self.widths.push(1);
                let payload = self.read(p, inner, depth + 1)?;
                self.options.push((i, self.widths.len()));
                Ok(Input::Optional(i, Box::new(payload)))
            }
            _ => Err(format!("unsupported wide record input type {ty:?}")),
        }
    }

    fn row(&self, state: &mut u64, boundary: bool) -> Vec<u64> {
        let mut row: Vec<_> = self
            .widths
            .iter()
            .map(|&width| {
                let value = splitmix(state);
                let max = u64::MAX >> (64 - width);
                if !boundary || width == 1 {
                    return value & max;
                }
                let high = 1 << (width - 1);
                let alternating = 0x5555_5555_5555_5555 & max;
                [
                    0,
                    1,
                    high - 1,
                    high,
                    max - 1,
                    max,
                    alternating,
                    max ^ alternating,
                ][(value & 7) as usize]
            })
            .collect();
        for &(tag, end) in &self.options {
            if row[tag] == 0 {
                row[tag + 1..end].fill(0);
            }
        }
        row
    }

    fn batch_size(&self) -> usize {
        (131072 / self.widths.len()).clamp(1, 256)
    }

    fn calls(&self, rows: &[Vec<u64>]) -> Vec<Call> {
        rows.iter()
            .map(|row| {
                let args = self
                    .params
                    .iter()
                    .map(|(_, input)| input.value(row))
                    .collect();
                (args, vec![])
            })
            .collect()
    }

    fn names(&self, emit: bool) -> Vec<String> {
        let mut names = Vec::with_capacity(self.widths.len());
        for (name, input) in &self.params {
            input.paths(name, &mut names, emit, &self.widths);
        }
        names
    }
}

impl Input {
    fn value(&self, row: &[u64]) -> Value {
        match self {
            Self::Scalar(i, None) => Value::Bool(row[*i] != 0),
            Self::Scalar(i, Some(t)) => Value::int(row[*i].into(), *t),
            Self::Array(items) => Value::Array(items.iter().map(|x| x.value(row)).collect()),
            Self::Record(id, fields) => {
                Value::Struct(*id, fields.iter().map(|(_, x)| x.value(row)).collect())
            }
            Self::Optional(i, payload) => {
                Value::Option((row[*i] != 0).then(|| Box::new(payload.value(row))))
            }
        }
    }

    fn paths(&self, path: &str, out: &mut Vec<String>, emit: bool, widths: &[u32]) {
        match self {
            Self::Scalar(_, Some(IntTy::Usize)) if emit => out.push(format!("({path} as u64)")),
            Self::Scalar(..) => out.push(path.to_owned()),
            Self::Array(items) => {
                for (i, item) in items.iter().enumerate() {
                    item.paths(&format!("{path}[{i}]"), out, emit, widths);
                }
            }
            Self::Record(_, fields) => {
                for (field, item) in fields {
                    item.paths(&format!("{path}.{field}"), out, emit, widths);
                }
            }
            Self::Optional(i, item) if emit => {
                // Render the same zero padding used during sampling without
                // evaluating a payload projection when the option is absent.
                out.push(format!(
                    "(match {path} {{ Some(_) => true, None => false }})"
                ));
                let local = format!("learnPayload{i}");
                let start = out.len();
                item.paths(&local, out, true, widths);
                for (expr, &width) in out[start..].iter_mut().zip(&widths[start..]) {
                    let zero = if width == 1 {
                        "false".to_string()
                    } else {
                        format!("0u{width}")
                    };
                    *expr = format!("(match {path} {{ Some({local}) => {expr}, None => {zero} }})");
                }
            }
            Self::Optional(_, item) => {
                out.push(format!("{path}.present"));
                item.paths(&format!("{path}.value"), out, false, widths);
            }
        }
    }
}

fn word(run: Run, result: IntTy) -> Result<u64, String> {
    if !clean_run(&run) {
        return Err("wide record learning requires clean interpreter runs".into());
    }
    let Outcome::Returned(Value::Int(value, ty)) = run.outcome else {
        return Err("wide record evaluation did not return an integer".into());
    };
    if ty != result || !ty.contains(value) {
        return Err("wide record result disagrees with its declared type".into());
    }
    Ok(value as u64)
}

fn evaluate(
    interpreter: &Interpreter<'_>,
    id: FnId,
    batch: &[Call],
    result: IntTy,
) -> Result<(Vec<u64>, u64), String> {
    let runs = interpreter
        .run_function_batch(id, batch)
        .map_err(|e| e.to_string())?;
    let mut labels = Vec::with_capacity(batch.len());
    let mut steps = 0;
    for run in runs {
        steps += run.steps;
        labels.push(word(run, result)?);
    }
    Ok((labels, steps))
}

impl Wide {
    // Keep normal numeric and dynamic encoders for supported signatures.
    // Only change representation on a layout failure, never a failed fit.
    pub(super) fn automatic(
        p: &Program,
        teacher: FnId,
        target: FnId,
        options: &super::Options,
    ) -> Result<Option<Self>, String> {
        let Task::Approx {
            structure: Structure::Auto,
            architecture: None | Some(Architecture::Auto),
            max_error: 0,
            sampling: Sampling::Generated(n),
            output_length: OutputLength::Aligned,
            hidden: HiddenWidth::Adaptive,
            probes: None,
            hops: None,
            objective,
            ..
        } = &options.task
        else {
            return Ok(None);
        };
        if Shape::with_inputs(p, teacher, target, None).is_ok() {
            return Ok(None);
        }
        let Ok(layout) = Layout::new(p, teacher, target) else {
            return Ok(None);
        };
        if options.native == Some(true) {
            return Err("wide records do not support --selection native".into());
        }
        Self::train(p, teacher, layout, *n, Method::Automatic(*objective)).map(Some)
    }

    pub(super) fn explicit(
        p: &Program,
        teacher: FnId,
        target: FnId,
        samples: usize,
    ) -> Result<Self, String> {
        Self::train(
            p,
            teacher,
            Layout::new(p, teacher, target)?,
            samples,
            Method::BitTree,
        )
    }

    pub(super) fn discover(
        p: &Program,
        teacher: FnId,
        target: FnId,
        samples: usize,
    ) -> Result<Self, String> {
        Self::train(
            p,
            teacher,
            Layout::new(p, teacher, target)?,
            samples,
            Method::Discover,
        )
    }

    pub(super) fn representation(
        p: &Program,
        teacher: FnId,
        target: FnId,
        samples: usize,
    ) -> Result<Self, String> {
        Self::train(
            p,
            teacher,
            Layout::new(p, teacher, target)?,
            samples,
            Method::Representation,
        )
    }

    pub(super) fn induce(
        p: &Program,
        teacher: FnId,
        target: FnId,
        samples: usize,
        options: &super::Options,
        probe_values: Option<Vec<u64>>,
    ) -> Result<Self, String> {
        Self::train(
            p,
            teacher,
            Layout::new(p, teacher, target)?,
            samples,
            Method::Induce {
                order: options.ranking,
                mode: options.counterexamples,
                probe_values,
                query_limit: options.probe_limit,
            },
        )
    }

    pub(super) fn memory(
        p: &Program,
        teacher: FnId,
        target: FnId,
        samples: usize,
    ) -> Result<Self, String> {
        Self::train(
            p,
            teacher,
            Layout::new(p, teacher, target)?,
            samples,
            Method::Memory,
        )
    }

    fn train(
        p: &Program,
        teacher: FnId,
        layout: Layout,
        samples: usize,
        method: Method,
    ) -> Result<Self, String> {
        layout.check_budget(
            samples,
            !matches!(
                method,
                Method::Representation | Method::Induce { .. } | Method::Memory
            ),
        )?;
        let mut state = TRAIN;
        let rows: Vec<_> = (0..samples)
            .map(|_| layout.row(&mut state, false))
            .collect();
        let interpreter = Interpreter::new(p)
            .map_err(|e| e.to_string())?
            .with_contract_checking(false);
        let mut labels = Vec::with_capacity(samples);
        for chunk in rows.chunks(layout.batch_size()) {
            let batch = layout.calls(chunk);
            labels.extend(evaluate(&interpreter, teacher, &batch, layout.result)?.0);
        }
        let bits = layout.result.bits();
        let mut induction_report = None;
        let (predictor, search) = match method {
            Method::Induce {
                order,
                mode,
                probe_values,
                query_limit,
            } => {
                let costs = (order != Order::Size).then(induction::Costs::builtin);
                let ranking = match &costs {
                    None => induction::Ranking::Size,
                    Some(c) if order == Order::Adaptive => induction::Ranking::Adaptive(c),
                    Some(c) => induction::Ranking::Learned(c),
                };
                let mut stats = induction::Stats::default();
                // Keep one interpreter worker across the adaptive calls.
                // Each label still comes from a fresh machine invocation.
                let args = |row: &[u64]| {
                    layout
                        .params
                        .iter()
                        .map(|(_, input)| input.value(row))
                        .collect::<Vec<_>>()
                };
                let program = if matches!(
                    mode,
                    induction::Counterexamples::Bit | induction::Counterexamples::Feedback
                ) {
                    interpreter.with_comparison_runner(teacher, |call| {
                        let query = |row: &[u64]| {
                            let (run, orderings) = call(&args(row)).map_err(|e| e.to_string())?;
                            Ok((word(run, layout.result)?, orderings))
                        };
                        if mode == induction::Counterexamples::Bit {
                            // Reduce the trace on the teacher side. Even its
                            // length would be extra information for the learner.
                            induction::learn_with_bit(
                                &rows, &layout.widths, &labels, bits,
                                |row, request| query(row).map(|(y, orders)| {
                                    (y, request.then(|| induction::comparison_bit(&orders)))
                                }),
                                ranking, induction::WORK_LIMIT, &layout.options, query_limit, &mut stats,
                            )
                        } else {
                            induction::learn_with_feedback(
                                &rows, &layout.widths, &labels, bits, query,
                                ranking, induction::WORK_LIMIT, &layout.options, query_limit, &mut stats,
                            )
                        }
                    })
                } else {
                    interpreter.with_function_runner(teacher, |call| {
                        let query = |row: &[u64]| {
                            word(call(&args(row)).map_err(|e| e.to_string())?, layout.result)
                        };
                        if mode == induction::Counterexamples::Opaque {
                            induction::learn_opaque(
                                &rows, &layout.widths, &labels, bits, query,
                                ranking, induction::WORK_LIMIT, &layout.options,
                                probe_values.as_deref().unwrap_or_default(), query_limit, &mut stats,
                            )
                        } else {
                            induction::learn_checked_with_core(
                                &rows, &layout.widths, &labels, bits, query,
                                ranking, induction::WORK_LIMIT, mode, &layout.options,
                                (mode == induction::Counterexamples::Guided).then_some((p, teacher)), &mut stats,
                            )
                        }
                    })
                }.map_err(|e| e.to_string())?.map_err(|e| {
                        let detail = if mode == induction::Counterexamples::Off {
                            String::new()
                        } else {
                            format!(", checked={}, found={}", stats.coverage.checked, stats.coverage.found)
                        };
                        format!(
                            "{e} (work={}, candidates={}, peak_classes={}, rounds={}, fallbacks={}, queries={}{detail})",
                            stats.work, stats.candidates, stats.peak_classes, stats.rounds, stats.fallbacks, stats.queries
                        )
                    })?;
                let digest =
                    costs.map(|c| format!("sha256:{:x}", Sha256::digest(c.table().as_bytes())));
                // Match rows_digest, preserving order independently of JSON whitespace.
                let probe_values_digest = probe_values.map(|values| {
                    let mut hash = Sha256::new();
                    for x in values {
                        hash.update(x.to_le_bytes());
                    }
                    format!("sha256:{:x}", hash.finalize())
                });
                induction_report = Some(InductionReport {
                    order,
                    mode,
                    stats,
                    digest,
                    probe_values_digest,
                    query_limit,
                });
                (Model::Program(program), None)
            }
            Method::Representation | Method::Memory => {
                // Only the checked teacher can label additional full-record
                // interventions. It cannot expose its source to the fitter.
                let query = |row: &[u64]| {
                    let args = layout
                        .params
                        .iter()
                        .map(|(_, input)| input.value(row))
                        .collect();
                    let (ys, _) =
                        evaluate(&interpreter, teacher, &[(args, vec![])], layout.result)?;
                    ys.first()
                        .copied()
                        .ok_or_else(|| "missing intervention answer".into())
                };
                let predictor = if matches!(method, Method::Memory) {
                    Model::Memory(memory::learn(&rows, &layout.widths, &labels, bits, query)?)
                } else {
                    Model::Expansion(representation::learn(
                        &rows,
                        &layout.widths,
                        &labels,
                        bits,
                        query,
                    )?)
                };
                (predictor, None)
            }
            Method::Automatic(objective) => {
                let (model, report) =
                    wide::search(&rows, &layout.widths, &labels, bits, objective)?;
                (model, Some(report))
            }
            Method::BitTree => (
                Model::BitTree(fit(&rows, &layout.widths, &labels, bits)?),
                None,
            ),
            Method::Discover => (
                Model::Graph(discover::learn(&rows, &layout.widths, &labels, bits)?),
                None,
            ),
        };
        Ok(Self {
            layout,
            predictor,
            search,
            induction: induction_report,
            samples,
        })
    }

    pub(super) fn body(&self, params: &[makoto_syntax::ast::Param]) -> Result<String, String> {
        if !params
            .iter()
            .map(|p| &p.name.name)
            .eq(self.layout.params.iter().map(|(name, _)| name))
        {
            return Err("wide record parameter names changed during emission".into());
        }
        let names = self.layout.names(true);
        let widths = &self.layout.widths;
        let expr = match &self.predictor {
            Model::Graph(g) => g.expression(&names, widths)?,
            Model::Expansion(m) => m.expression(&names, widths)?,
            Model::Program(m) => m.expression(&names)?,
            Model::Memory(m) => m.expression(&names)?,
            Model::BitTree(forest) => forest.expression(&names, widths)?,
            Model::Numeric {
                model,
                columns,
                inputs,
                output,
            } => {
                let features: Vec<_> = columns
                    .iter()
                    .map(|&j| {
                        let name = &names[j];
                        if widths[j] == 1 {
                            format!("(if {name} {{ 1i64 }} else {{ 0i64 }})")
                        } else {
                            format!("({name} as i64)")
                        }
                    })
                    .collect();
                let mut prefix = String::from("learn");
                while params.iter().any(|p| p.name.name.starts_with(&prefix)) {
                    prefix.push('_');
                }
                let code = model
                    .emit(&features, inputs, *output, &prefix)
                    .ok_or("cannot safely emit this wide-record model")?;
                format!(
                    "{}({}) as {}",
                    code.statements,
                    code.value,
                    self.layout.result.name()
                )
            }
        };
        let text = format!("fn candidate() {{\n{expr}\n}}");
        let source = makoto_syntax::format_file(FileId(0), &text)
            .map_err(|_| "could not format the record expression")?;
        Ok(source[source.find('{').ok_or("missing function body")?..]
            .trim_end()
            .to_string())
    }

    pub(super) fn validate(
        &self,
        p: &Program,
        teacher: FnId,
        target: FnId,
    ) -> Result<Json, String> {
        let layout = &self.layout;
        if &Layout::new(p, teacher, target)? != layout {
            return Err("wide record input layout changed after emission".into());
        }
        let interpreter = Interpreter::new(p)
            .map_err(|e| e.to_string())?
            .with_contract_checking(false);
        let mut report =
            json!({"sampling":"generated", "exhaustive":false, "max_error":0, "total_error":0});
        let mut inputs = 0usize;
        let (mut teacher_steps, mut candidate_steps) = (0u64, 0u64);
        // Recreate training rows, then query two independent streams only
        // after fitting. Never keep full interpreter values for an entire panel.
        for (panel, seed, count) in [
            ("training", TRAIN, self.samples),
            ("random_holdout", RANDOM, 4096),
            ("boundary_holdout", BOUNDARY, 512),
        ] {
            let mut state = seed;
            let mut digest = Sha256::new();
            for start in (0..count).step_by(layout.batch_size()) {
                let n = (count - start).min(layout.batch_size());
                let rows: Vec<_> = (0..n)
                    .map(|_| layout.row(&mut state, seed == BOUNDARY))
                    .collect();
                let batch = layout.calls(&rows);
                let (expected, t) = evaluate(&interpreter, teacher, &batch, layout.result)?;
                let (actual, c) = evaluate(&interpreter, target, &batch, layout.result)?;
                teacher_steps += t;
                candidate_steps += c;
                for (i, row) in rows.iter().enumerate() {
                    for value in row {
                        digest.update(value.to_le_bytes());
                    }
                    let predicted = self.predictor.predict(row);
                    if predicted != Some(expected[i]) || actual[i] != expected[i] {
                        return Err(format!(
                            "wide record {panel} row {}: teacher {}, model {predicted:?}, emitted {}",
                            start + i,
                            expected[i],
                            actual[i]
                        ));
                    }
                }
            }
            inputs += count;
            report[panel] = json!({
                "inputs":count, "exact":count, "seed":seed,
                "rows_digest":format!("sha256:{:x}", digest.finalize()),
            });
        }
        report["inputs"] = json!(inputs);
        report["exact"] = json!(inputs);
        report["teacher_steps"] = json!(teacher_steps);
        report["candidate_steps"] = json!(candidate_steps);
        Ok(report)
    }

    pub(super) fn model(&self) -> Json {
        fn branch(tree: &Tree) -> Json {
            match tree {
                Tree::Leaf(value) => json!(value),
                Tree::Split { test, low, high } => json!({
                    "column":test.column, "bit":test.bit, "low":branch(low), "high":branch(high)
                }),
            }
        }
        let names = self.layout.names(false);
        let (mut info, columns) = match &self.predictor {
            Model::Memory(m) => {
                let columns = m.axes.iter().map(|a| a.column).collect();
                let axes: Vec<_> = m
                    .axes
                    .iter()
                    .map(|a| json!({"column":a.column,"width":a.width}))
                    .collect();
                let blocks: Vec<_> = m
                    .blocks
                    .iter()
                    .map(|b| match b {
                        memory::Block::Flat => json!({"flat":true}),
                        memory::Block::Table(v) => {
                            json!({"entries":v.iter().map(i128::to_string).collect::<Vec<_>>()})
                        }
                        memory::Block::Split {
                            axis,
                            cut,
                            low,
                            high,
                            delta,
                        } => json!({
                            "axis":axis,"cut":cut,"low":low,"high":high,"delta":delta.to_string()
                        }),
                    })
                    .collect();
                (
                    json!({"family":"memory","additional_queries":m.queries,
                    "memory":{"base":m.base.to_string(),"axes":axes,"blocks":blocks,
                        "root":m.root,"reused":m.reused}}),
                    columns,
                )
            }
            Model::Program(m) => {
                let InductionReport {
                    order,
                    mode,
                    stats,
                    digest,
                    probe_values_digest,
                    query_limit,
                } = self.induction.as_ref().expect("induction report");
                let mut columns = BTreeSet::new();
                let code: Vec<_> = m
                    .steps()
                    .iter()
                    .map(|s| {
                        let mut step = json!({"op":s.op.name(),"width":s.width,"args":s.args});
                        match s.op {
                            induction::Op::Field(j) => {
                                columns.insert(j);
                                step["column"] = json!(j);
                            }
                            induction::Op::Literal(x) => step["value"] = json!(x),
                            _ => {}
                        }
                        step
                    })
                    .collect();
                let rounds: Vec<_> = m
                    .rounds
                    .iter()
                    .map(|r| {
                        json!({
                            "witnesses":r.witnesses,"candidates":r.candidates,
                            "classes":r.classes,"instructions":r.instructions
                        })
                    })
                    .collect();
                let mut info = json!({
                    "family":"program","program":code,"ranking":order.name(),
                    "cost_table_digest":digest,
                    "search":{"work":stats.work,"work_limit":induction::WORK_LIMIT,
                        "candidates":stats.candidates,"peak_classes":stats.peak_classes,
                        "rounds":stats.rounds,"fallbacks":stats.fallbacks},
                    "additional_queries":m.queries,"refinement":rounds
                });
                if *order == Order::Adaptive {
                    info["search"]["size_work"] = json!(stats.size_work);
                    info["search"]["learned_work"] = json!(stats.work - stats.size_work);
                    info["search"]["selected"] = json!(if stats.selected_size == Some(true) {
                        "size"
                    } else {
                        "learned"
                    });
                }
                if *mode != induction::Counterexamples::Off {
                    let c = &stats.coverage;
                    info["counterexamples"] = json!({
                        "mode":mode.name(), "checked":c.checked, "queries":c.queries,
                        "found":c.found, "exhaustive":c.exhaustive,
                        "corrections":c.corrections, "refits":c.refits
                    });
                    if c.grid_side != 0 {
                        info["counterexamples"]["grid_side"] = json!(c.grid_side);
                    }
                    if *mode == induction::Counterexamples::Bit {
                        info["counterexamples"]["feedback_bits"] = json!(c.feedback_bits);
                    }
                    if matches!(
                        mode,
                        induction::Counterexamples::Bit | induction::Counterexamples::Feedback
                    ) {
                        info["counterexamples"]["feedback_queries"] = json!(c.feedback_queries);
                        info["counterexamples"]["feedback_found"] = json!(c.feedback_found);
                    }
                    if matches!(
                        mode,
                        induction::Counterexamples::Opaque
                            | induction::Counterexamples::Bit
                            | induction::Counterexamples::Feedback
                    ) {
                        info["counterexamples"]["opaque_queries"] = json!(c.opaque_queries);
                        info["counterexamples"]["opaque_found"] = json!(c.opaque_found);
                        info["counterexamples"]["range_guards"] = json!(c.range_guards);
                        info["counterexamples"]["shift_guards"] = json!(c.shift_guards);
                        if *query_limit != induction::QUERY_LIMIT {
                            info["counterexamples"]["query_limit"] = json!(query_limit);
                        }
                        if let Some(hash) = probe_values_digest {
                            info["counterexamples"]["probe_values_digest"] = json!(hash);
                            info["counterexamples"]["probe_values"] = json!(c.probe_values);
                            info["counterexamples"]["value_queries"] = json!(c.value_queries);
                            info["counterexamples"]["value_found"] = json!(c.value_found);
                        }
                    }
                    if *mode == induction::Counterexamples::Guided {
                        info["counterexamples"]["guidance_values"] = json!(c.guidance_values);
                        info["counterexamples"]["guided_queries"] = json!(c.guided_queries);
                        info["counterexamples"]["guided_found"] = json!(c.guided_found);
                    }
                }
                (info, columns)
            }
            Model::Expansion(m) => {
                let axes: Vec<_> = m
                    .axes
                    .iter()
                    .map(|a| json!({"column":a.column,"scales":a.scales}))
                    .collect();
                let terms: Vec<_> = m
                    .terms
                    .iter()
                    .map(|t| json!({"coefficient":t.coefficient.to_string(),"factors":t.factors}))
                    .collect();
                let columns = m.axes.iter().map(|a| a.column).collect();
                (
                    json!({"family":"numeric-expansion","additional_queries":m.queries,
                    "representation":{"axes":axes, "terms":terms, "intercept":m.intercept.to_string()}}),
                    columns,
                )
            }
            Model::Graph(g) => {
                let active = g.active();
                let columns = active.iter().map(|b| b.column).collect();
                (
                    json!({"family":"graph","used_bits":active.len(),"graph":describe(g)}),
                    columns,
                )
            }
            Model::BitTree(forest) => {
                let active = forest.active();
                let columns: BTreeSet<_> = active.iter().map(|b| b.column).collect();
                (
                    json!({
                        "family":"bit-tree", "used_bits":active.len(),
                        "trees":forest.trees.iter().map(branch).collect::<Vec<_>>()
                    }),
                    columns,
                )
            }
            Model::Numeric { model, columns, .. } => {
                let mut used = vec![false; columns.len()];
                numeric::mark_columns(model, &mut used);
                let active = columns
                    .iter()
                    .zip(used)
                    .filter_map(|(&j, b)| b.then_some(j))
                    .collect();
                (numeric::parameters(model), active)
            }
        };
        let features: Vec<_> = columns.iter().map(|&i| &names[i]).collect();
        info["architecture"] = json!(if matches!(self.predictor, Model::Program(_)) {
            "induced"
        } else if matches!(self.predictor, Model::Expansion(_) | Model::Memory(_)) {
            "learned"
        } else if matches!(self.predictor, Model::Graph(_)) {
            "discovered"
        } else if self.search.is_some() {
            "auto"
        } else {
            "bit-tree"
        });
        info["max_error"] = json!(0);
        info["observations"] = json!(
            self.samples
                + match &self.predictor {
                    Model::Expansion(m) => m.queries,
                    Model::Program(m) => m.queries,
                    Model::Memory(m) => m.queries,
                    _ => 0,
                }
        );
        info["training_rows"] = json!(self.samples);
        info["scalar_coordinates"] = json!(self.layout.widths.len());
        info["input_bits"] = json!(self.layout.widths.iter().sum::<u32>());
        info["output_bits"] = json!(self.layout.result.bits());
        info["active_features"] = json!(features);
        info["active_columns"] = json!(columns);
        if let Some(search) = &self.search {
            let metrics = |m: wide::Metrics| json!({"exact":m.exact,"max_error":m.max_error});
            info["training_rows"] = json!(search.training_rows);
            info["validation_rows"] = json!(search.validation_rows);
            info["refit_rows"] = json!(search.trials[search.selected].refit_rows);
            info["numeric_columns"] = json!(search.numeric_columns);
            info["selected_trial"] = json!(search.selected);
            info["family"] = json!(search.trials[search.selected].family);
            info["trials"] = Json::Array(
                search
                    .trials
                    .iter()
                    .map(|t| {
                        let mut entry = json!({
                            "family":t.family,"capacity":t.capacity,"cost":t.cost,"size":t.size,
                            "refit_rows":t.refit_rows,
                            "validation_before_refit":t.validation.map(metrics),
                            "score":t.score.map(metrics),"rejection":t.rejection,
                        });
                        if let Some(depth) = t.depth_limit {
                            entry["depth_limit"] = json!(depth);
                        }
                        entry
                    })
                    .collect(),
            );
        }
        info
    }
}

fn describe(g: &Graph) -> Json {
    fn wire(w: &Wire) -> Json {
        match w {
            Wire::Input(b) => json!({"column":b.column,"bit":b.bit}),
            Wire::Value(v) => json!(v),
            Wire::Node(i) => json!({"node":i}),
        }
    }
    let nodes: Vec<_> = g
        .nodes()
        .iter()
        .map(|n| {
            json!({
                "table":n.table,"pins":n.pins.iter().map(wire).collect::<Vec<_>>()
            })
        })
        .collect();
    json!({
        "depth":g.depth(),
        "parent_counts":g.parent_counts(),
        "tables":g.tables(),
        "nodes":nodes,
        "outputs":g.outputs().iter().map(wire).collect::<Vec<_>>(),
    })
}
