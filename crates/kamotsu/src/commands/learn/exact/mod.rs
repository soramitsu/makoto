//! Learn functions whose inputs, outputs or errors do not fit the original
//! 64-bit fitter. Observations, coefficients, predictions and errors remain
//! arbitrary-precision integers from the JSON file to the emitted source.
//!
//! What was measured on inputs and what the native checker proved about the
//! published specification are separate results, here and in the report.
mod data;
mod emit;
mod evaluate;
mod explore;
mod layout;
mod proof;
mod request;
mod warm;

pub(super) use warm::Wide;

pub(super) use evaluate::command as evaluate;

use super::fit::{self, teacher_digest};
use super::{check_output, generate, publish, refuse, Ctx, Format, WorkDir, FAILURE};
use crate::package::{frozen, graph, Package};
use crate::{compiler, review};
use data::{Examples, Table};
use emit::{Declared, Emitter, Signature};
use explore::{measure, settle, summary, Data, Found, Plan, Row, Settings};
use layout::{axis, range, type_name, wide, Layout};
use makoto_core::{FnId, Program, QName, Ty};
use makoto_learn::exact::{Axis, Candidate, Family, Formula, Model, MAX_TABLE};
use num_bigint::BigInt;
use ofuda::Snapshot;
use proof::Proof;
use request::{Request, Source};
use serde_json::{json, Value as Json};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

const LIMITS: (usize, usize) = (16, 8);

fn supports_big(root: &Path) -> bool {
    std::fs::read_to_string(root.join("Kamotsu.toml"))
        .ok()
        .and_then(|text| ofuda::parse_manifest(&text, makoto_base::FileId(0)).ok())
        .is_some_and(|m| m.language.is_02())
}

/// Use this path when the original learner cannot represent the request.
/// `strict` says whether its own parser accepted the same options.
pub(super) fn intercept(ctx: &Ctx, args: &[String], strict: bool) -> Option<Result<(), i32>> {
    let request = Request::parse(args).ok()?;
    let chosen = match &request.source {
        Source::Examples(path) => match Table::read(path) {
            Ok(table) => !strict || table.needs_exact(),
            Err(_) => false,
        },
        Source::Teacher(name) => {
            // A 0.1 package has only machine integers. Check that cheaply.
            if !supports_big(&ctx.root) {
                return None;
            }
            let package = match crate::package::load(&ctx.root) {
                Ok(package) => package,
                // The original path reports the same errors for its options.
                Err(_) if strict => return None,
                Err(error) => {
                    ctx.report_load(Err(error));
                    return Some(Err(FAILURE));
                }
            };
            let p = package.program();
            let Some(id) = p.fns.iter().position(|f| f.name == *name) else {
                // The original path reports this when it accepts the options.
                return (!strict).then(|| {
                    let message = format!("unknown function `{name}`");
                    Err(refuse(ctx, message))
                });
            };
            let id = FnId(id as u32);
            let layout = Layout::new(p, id, LIMITS).ok()?;
            let mut types = layout.inputs.iter().chain(&layout.outputs);
            let big = types.clone().any(Ty::is_big);
            big || !strict || (types.any(wide) && !super::bit_tree::applies(p, id))
        }
    };
    chosen.then(|| run(ctx, &request))
}

/// Observed rows tried as contract examples.
const SAMPLES: usize = 8;

struct Teacher {
    name: QName,
    identity: String,
    declared: Declared,
}

/// Where the learned function goes and what surrounds it.
struct Target<'a> {
    name: &'a QName,
    layout: Layout,
    signature: Signature,
    implementation: String,
    spec: String,
    /// The target already has a declaration and contract.
    existing: bool,
}

/// The generated code and its interface.
struct Draft {
    code: String,
    /// The declaration with the model's formula as its postcondition, without
    /// the final semicolon. Unused for an existing declaration.
    declaration: String,
    functions: Vec<QName>,
    /// The function that compares the target with the original, and its source.
    agreement: Option<(QName, String)>,
}

/// One proposed interface and body.
struct Attempt {
    contract: &'static str,
    /// Where the contract examples come from and which were left out.
    examples: Json,
    snapshot: Snapshot,
    /// The same package with a function that compares it with the original.
    compared: Option<Snapshot>,
}

/// Why an attempt was not published.
struct Rejected {
    reason: String,
    /// The comparison with the original is not the cause.
    contract: bool,
}

/// A row that illustrates the contract, with the learned outputs.
struct Sample {
    x: Row,
    y: Row,
    observed: bool,
}

struct Checked {
    contract: &'static str,
    examples: Json,
    compared: bool,
    snapshot: Snapshot,
    package: Package,
    proof: Proof,
}

fn read<'a>(snapshot: &'a Snapshot, path: &str) -> Result<&'a str, String> {
    let bytes = snapshot.get(path).unwrap_or_default();
    std::str::from_utf8(bytes).map_err(|e| format!("{path}: {e}"))
}

fn text_error(n: &BigInt) -> String {
    let digits = n.to_string();
    if digits.len() > 40 {
        format!("at least 2^{}", n.bits() - 1)
    } else {
        digits
    }
}

impl Target<'_> {
    fn paths(&self) -> [String; 2] {
        let module = &self.name.module;
        [
            format!("src/{module}.mkt"),
            format!("src/{module}.spec.mkt"),
        ]
    }

    /// Rows that could illustrate the contract, short observations first. Rows
    /// that nobody observed follow, if `derive` allows them.
    fn candidates(&self, models: &[&Model], data: &Data, derive: bool) -> Vec<Sample> {
        let sample = |x: &Row, observed: bool| {
            let outputs = models.iter().zip(&self.layout.outputs);
            Sample {
                x: x.clone(),
                y: outputs
                    .map(|(m, ty)| range(ty).clamp(m.predict(x)))
                    .collect(),
                observed,
            }
        };
        let mut rows: Vec<(bool, u64, Sample)> = data
            .rows
            .iter()
            .zip(&data.labels)
            .map(|(x, y)| {
                let s = sample(x, true);
                let bits = x.iter().chain(&s.y).map(BigInt::bits).sum();
                (s.y != *y, bits, s)
            })
            .collect();
        rows.sort_by(|a, b| (a.0, a.1, &a.2.x).cmp(&(b.0, b.1, &b.2.x)));
        let mut rows: Vec<Sample> = rows.into_iter().map(|r| r.2).take(SAMPLES).collect();
        if derive {
            let axes: Vec<Axis> = self.layout.inputs.iter().map(axis).collect();
            for x in [0, 1, -1].map(|n| vec![BigInt::from(n); axes.len()]) {
                let fits = axes.iter().zip(&x).all(|(a, n)| a.contains(n));
                if fits && rows.iter().all(|r| r.x != x) {
                    rows.push(sample(&x, false));
                }
            }
        }
        rows
    }

    fn admits(&self, s: &Sample) -> String {
        let (args, good) = self.layout.literals(&s.x, &s.y);
        format!(
            "\nexample {}({}) admits {good};",
            self.name.name,
            args.join(", ")
        )
    }

    /// Any other value of the result type is wrong. Change the shortest one.
    fn forbids(&self, s: &Sample) -> String {
        let mut other = s.y.clone();
        let k = (0..other.len())
            .min_by_key(|&k| other[k].bits())
            .expect("an output");
        let r = range(&self.layout.outputs[k]);
        other[k] += 1;
        if !r.contains(&other[k]) {
            other[k] -= 2;
        }
        let (args, bad) = self.layout.literals(&s.x, &other);
        format!(
            "\nexample {}({}) forbids {bad};",
            self.name.name,
            args.join(", ")
        )
    }

    fn snapshot(
        &self,
        base: &Snapshot,
        implementation: String,
        spec: String,
    ) -> Result<Snapshot, String> {
        let mut files: BTreeMap<String, Vec<u8>> = base
            .paths()
            .map(|path| (path.to_owned(), base.get(path).expect("member").to_vec()))
            .collect();
        let [code, sealed] = self.paths();
        files.insert(code, implementation.into_bytes());
        if !spec.is_empty() {
            files.insert(sealed, spec.into_bytes());
        }
        Snapshot::from_files(files, None)
            .map_err(|_| "invalid source inventory for the learned function".into())
    }

    fn draft(
        &self,
        teacher: Option<&Teacher>,
        found: &Found,
        bound: &BigInt,
    ) -> Result<Draft, String> {
        let models: Vec<&Model> = found.models.iter().map(|c| &c.model).collect();
        let mut taken = emit::names(&[&self.implementation, &self.spec]);
        taken.extend(self.signature.names.iter().cloned());
        let name = &self.name.name;
        let emitted =
            Emitter::new(&self.layout, &self.signature, name, taken.clone()).function(&models);
        taken.extend(emitted.helper_names.iter().cloned());
        let member = |name: &str| QName::new(&self.name.module, name);
        let mut functions = vec![self.name.clone()];
        functions.extend(emitted.helper_names.iter().map(|h| member(h)));
        let none = Vec::new();
        let requires = teacher.map_or(&none, |t| &t.declared.requires);
        let agreement = teacher.map(|t| {
            let pair = [t.name.name.as_str(), name];
            let (helper, text) = emit::agreement(
                &self.layout,
                &self.signature,
                &mut taken,
                pair,
                requires,
                bound,
            );
            (member(&helper), text)
        });
        if self.existing {
            let code = emit::replace_body(&self.implementation, name, &emitted.body)?;
            return Ok(Draft {
                code: append(&code, &emitted.helpers),
                declaration: String::new(),
                functions,
                agreement,
            });
        }
        let origin = teacher.map_or_else(
            || "labeled examples".to_owned(),
            |t| format!("`{}`", t.name),
        );
        let header = format!(
            "/// Learned from {origin}.\npub fn {name}{}{}",
            self.signature.parameters, self.signature.result
        );
        let code = format!("{header} {}\n{}", emitted.body, emitted.helpers);
        let mut declaration = header;
        for clause in requires {
            write!(declaration, "\n    requires {clause}").unwrap();
        }
        for clause in &emitted.clauses {
            write!(declaration, "\n    ensures {clause}").unwrap();
        }
        Ok(Draft {
            code: append(&self.implementation, &code),
            declaration,
            functions,
            agreement,
        })
    }

    fn attempt(
        &self,
        base: &Snapshot,
        draft: &Draft,
        contract: &'static str,
        ensures: &[String],
        (examples, account): (&str, &Json),
    ) -> Result<Attempt, String> {
        let mut spec = self.spec.clone();
        if !self.existing {
            let mut text = draft.declaration.clone();
            for clause in ensures {
                write!(text, "\n    ensures {clause}").unwrap();
            }
            spec = append(&spec, &format!("{text};\n{examples}"));
        }
        let compared = draft
            .agreement
            .as_ref()
            .map(|(_, text)| self.snapshot(base, append(&draft.code, text), spec.clone()))
            .transpose()?;
        Ok(Attempt {
            contract,
            examples: account.clone(),
            snapshot: self.snapshot(base, draft.code.clone(), spec)?,
            compared,
        })
    }
}

/// A context for work that is not published and prints nothing.
fn trial<'r>(ctx: &Ctx, root: &Path, reporter: &'r crate::Reporter) -> Ctx<'r> {
    Ctx {
        root: root.to_owned(),
        reporter,
        request: ctx.request.clone(),
    }
}

fn append(old: &str, new: &str) -> String {
    if old.trim().is_empty() {
        format!("{}\n", new.trim())
    } else if new.trim().is_empty() {
        old.to_owned()
    } else {
        format!("{}\n\n{}\n", old.trim_end(), new.trim())
    }
}

/// Compare the compiled function with the model on every measured input.
fn verify(
    p: &Program,
    target: &Target,
    models: &[&Model],
    data: [&Data; 2],
) -> Result<u64, String> {
    let id = fit::teacher(p, target.name)?;
    let layout = Layout::new(p, id, LIMITS)?;
    if layout.inputs != target.layout.inputs || layout.outputs != target.layout.outputs {
        return Err("the edit changed the target's signature".into());
    }
    explore::drive(p, target.name, id, &layout, |oracle| {
        for x in data.iter().flat_map(|d| &d.rows) {
            let actual = oracle
                .label(x)?
                .ok_or("the learned function rejects a measured input")?;
            for ((m, ty), y) in models.iter().zip(&layout.outputs).zip(&actual) {
                if range(ty).clamp(m.predict(x)) != *y {
                    return Err("emitted code disagrees with the fitted model".into());
                }
            }
        }
        Ok(oracle.usage.steps)
    })
}

fn describe_formula(f: &Formula) -> Json {
    let terms: Vec<_> = f
        .terms
        .iter()
        .map(|(powers, c)| json!({"exponents": powers, "coefficient": c.to_string()}))
        .collect();
    json!({
        "terms": terms, "constant": f.constant.to_string(), "divisor": f.divisor.to_string(),
    })
}

fn describe_model(m: &Model) -> Json {
    match m {
        Model::Leaf(f) => describe_formula(f),
        Model::Split { cut, below, above } => json!({
            "cut": {
                "weights": cut.weights.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "limit": cut.limit.to_string(),
                "largest_below": cut.gap.0.to_string(),
                "smallest_above": cut.gap.1.to_string(),
            },
            "below": describe_model(below),
            "above": describe_model(above),
        }),
    }
}

/// Families in plain words, with the size a reader can check in the source.
fn describe_kind(c: &Candidate) -> String {
    let leaves = c.model.leaves();
    match c.family {
        Family::Piecewise => format!("a piecewise model with {} formulas", leaves.len()),
        Family::Table => format!("a table with {} cells", leaves.len()),
        Family::Polynomial => format!("a polynomial model of degree {}", leaves[0].degree()),
        Family::Affine => "an affine model".into(),
        other => format!("a {} model", other.name()),
    }
}

fn run(ctx: &Ctx, request: &Request) -> Result<(), i32> {
    let fail = |message: String| refuse(ctx, message);
    let name = &request.target;
    let destination = request.out.clone().unwrap_or_else(|| {
        ctx.target()
            .join("learn")
            .join(format!("{}-{}", name.module, name.name))
    });
    check_output(&ctx.root, &destination)
        .map_err(|e| fail(format!("invalid output {}: {e}", destination.display())))?;

    let table = match &request.source {
        Source::Examples(path) => Some(Table::read(path).map_err(fail)?),
        Source::Teacher(_) => None,
    };
    let scratch = if table.is_some() && super::standalone(ctx, name, request.implicit_target)? {
        Some(generate::library(&name.module, true).map_err(|e| fail(e.to_string()))?)
    } else {
        None
    };
    let directory = scratch.as_ref().map_or(ctx.root.as_path(), WorkDir::path);
    let graph = graph::discover(directory).map_err(|err| {
        ctx.diags(&err.diagnostics, &err.map);
        FAILURE
    })?;
    let root = &graph.nodes[&graph.root];
    if graph.nodes.len() != 1 || graph.source_lock.is_some() || root.manifest.generator.is_some() {
        return Err(fail(
            "learn needs an editable standalone package without dependencies or a pinned generator"
                .into(),
        ));
    }
    if !root.owned_modules().contains(&name.module) {
        return Err(fail("the target module must belong to this package".into()));
    }
    if !root.manifest.language.is_02() {
        return Err(fail(
            "these integers need BigInt, which requires `makoto = \"0.2.0\"` in Kamotsu.toml"
                .into(),
        ));
    }
    let original = if scratch.is_some() {
        None
    } else {
        let package = ctx
            .report_load(frozen::compile(directory, graph.clone()))
            .ok_or(FAILURE)?;
        compiler::check(ctx, &package)?;
        Some(package)
    };
    let program = original.as_ref().map(Package::program);
    let find = |q: &QName| {
        let p = program?;
        let i = p.fns.iter().position(|f| f.name == *q)?;
        Some((p, FnId(i as u32)))
    };

    // Resolve the interface and the observations.
    let existing = find(name);
    if existing.is_some() && request.implicit_target {
        return Err(fail(format!(
            "{name} already exists. Choose a target explicitly with --as"
        )));
    }
    let source = |suffix: &str| -> Result<String, i32> {
        read(&root.snapshot, &format!("src/{}{suffix}", name.module))
            .map(str::to_owned)
            .map_err(fail)
    };
    let (implementation, spec) = (source(".mkt")?, source(".spec.mkt")?);
    let declared = existing
        .map(|(p, _)| {
            let id = fit::teacher(p, name)?;
            Ok((
                Layout::new(p, id, LIMITS)?,
                Signature::of(&implementation, &name.name)?,
            ))
        })
        .transpose()
        .map_err(fail)?;
    let mut examples: Option<Examples> = None;
    let mut teacher = None;
    let (layout, signature) = if let Source::Teacher(from) = &request.source {
        if from == name || from.module != name.module {
            return Err(fail(
                "choose two distinct functions in the same module owned by this package".into(),
            ));
        }
        let p = program.expect("a teacher has a package");
        let id = fit::measurable(p, from).map_err(fail)?;
        let layout = Layout::new(p, id, LIMITS).map_err(fail)?;
        let identity = teacher_digest(p, id)
            .ok_or_else(|| fail("cannot identify the teacher's executable closure".into()))?;
        teacher = Some(Teacher {
            name: from.clone(),
            identity,
            declared: Declared::read(&spec, &implementation, from).map_err(fail)?,
        });
        match declared {
            Some((target, signature)) => {
                if target.inputs != layout.inputs || target.outputs != layout.outputs {
                    return Err(fail(
                        "learning needs matching parameter and result types".into(),
                    ));
                }
                (target, signature)
            }
            None => (
                layout,
                Signature::of(&implementation, &from.name).map_err(fail)?,
            ),
        }
    } else {
        let table = table.as_ref().expect("labeled examples");
        let data = table.decode().map_err(fail)?;
        let pair = if let Some((layout, signature)) = declared {
            table
                .check_types(&data, &layout.inputs, &layout.outputs)
                .map_err(fail)?;
            (layout, signature)
        } else {
            let count = data.labels[0].len();
            let layout = Layout::columns(data.inputs.clone(), data.output.clone(), count);
            let signature = Signature::columns(&layout);
            (layout, signature)
        };
        examples = Some(data);
        pair
    };
    let target = Target {
        name,
        layout,
        signature,
        implementation,
        spec,
        existing: existing.is_some(),
    };

    // Collect labels, then search for a model.
    let keep_all = request.family == Family::Table;
    let settings = Settings {
        outputs: &target.layout.outputs,
        family: request.family,
        accurate: request.accurate,
    };
    let max_error = &request.max_error;
    let explored = if let Some(t) = &teacher {
        let (p, id) = find(&t.name).expect("resolved teacher");
        // The teacher's record types can differ from the target's.
        let layout = Layout::new(p, id, LIMITS).map_err(fail)?;
        let rows = match &request.inputs {
            Some(path) => Some(data::rows(path, &layout.inputs).map_err(fail)?),
            None => None,
        };
        let axes = match &request.bounds {
            Some(text) => data::bounds(text, &layout.inputs).map_err(fail)?,
            None => layout.inputs.iter().map(axis).collect(),
        };
        explore::drive(p, &t.name, id, &layout, |oracle| {
            let plan = if let Some(rows) = rows {
                Plan::provided(oracle, rows, &layout.inputs, keep_all, request.probes)
            } else {
                let anchors = explore::constants(p, id);
                // A table has one cell per training row.
                let samples = request.samples.or(keep_all.then_some(MAX_TABLE));
                Plan::generated(oracle, axes, anchors, samples, request.probes)
            }?;
            settle(&settings, &plan, max_error, Some(oracle))
        })
    } else {
        let mut all = Data::default();
        let data = examples.expect("labeled examples");
        for (x, y) in data.rows.into_iter().zip(data.labels) {
            all.push(x, y);
        }
        let plan = Plan::observed(all, "examples", keep_all, 0);
        settle(&settings, &plan, max_error, None)
    }
    .map_err(fail)?;
    let (found, budget) = (explored.found, &explored.budget);
    if let Some((family, rows)) = explored.missed {
        let looser = found.as_ref().map(|found| {
            let models: Vec<&Model> = found.models.iter().map(|c| &c.model).collect();
            let kind = describe_kind(worst(&found.models));
            let s = measure(&models, settings.outputs, &found.train);
            format!(
                "The best one found is {kind} with maximum error {} on {} inputs. To accept that error, rerun with --max-error {budget}",
                text_error(&s.max_error),
                found.train.rows.len()
            )
        });
        let detail = looser.unwrap_or_else(|| {
            format!(
                "The closest {} model still misses some of {rows} inputs",
                family.name()
            )
        });
        let mut hint = String::new();
        if teacher.is_some() && request.bounds.is_none() && request.inputs.is_none() {
            hint.push_str(
                ". Restrict the inputs with --bounds or --inputs to learn a smaller domain",
            );
        }
        if request.family != Family::Table && explored.size <= MAX_TABLE {
            hint.push_str(
                ". Use --architecture table to repeat the observations without generalizing",
            );
        }
        let wanted = if request.max_error == BigInt::default() {
            "reproduces every observation exactly".to_owned()
        } else {
            format!(
                "stays within --max-error {}",
                text_error(&request.max_error)
            )
        };
        return Err(fail(format!(
            "no model {wanted}. {detail}{hint}. Nothing was written"
        )));
    }
    let found = *found.expect("a model within the budget");
    let models: Vec<&Model> = found.models.iter().map(|c| &c.model).collect();
    let train = measure(&models, settings.outputs, &found.train);
    let held = measure(&models, settings.outputs, &found.holdout);
    let exact = train.max_error == BigInt::default() && held.max_error == BigInt::default();
    for c in &found.models {
        ctx.reporter
            .status("Kamotsu", format!("fitted {}", describe_kind(c)));
    }

    // Compile, test and prove each proposed interface.
    let bound = if exact {
        BigInt::default()
    } else {
        max_error.clone()
    };
    let draft = target
        .draft(teacher.as_ref(), &found, &bound)
        .map_err(fail)?;
    let stage = WorkDir::create(&std::env::temp_dir()).map_err(|e| fail(e.to_string()))?;
    let compile = |ctx: &Ctx, snapshot: &Snapshot| {
        let mut graph = graph.clone();
        let node = graph.nodes.get_mut(&graph.root).expect("root");
        node.snapshot = snapshot.clone();
        ctx.report_load(frozen::compile(directory, graph))
            .ok_or(FAILURE)
    };
    let mut attempts = Vec::new();
    if target.existing {
        attempts.push(target.attempt(&root.snapshot, &draft, "declared", &[], ("", &Json::Null)));
    } else {
        // The checker cannot evaluate every example with large values. Ask it
        // about several before sealing the ones that it accepts.
        let samples = target.candidates(&models, &found.train, teacher.is_none());
        let text: String = samples
            .iter()
            .flat_map(|s| [target.admits(s), target.forbids(s)])
            .collect();
        let probe = target
            .attempt(&root.snapshot, &draft, "formula", &[], (&text, &Json::Null))
            .map_err(fail)?;
        let reporter = crate::Reporter::silent();
        let quiet = &trial(ctx, stage.path(), &reporter);
        let open = compile(quiet, &probe.snapshot)
            .and_then(|package| proof::open_examples(quiet, &package, target.name))
            .map_err(|_| {
                let reason = reporter.first_error().unwrap_or_else(|| "unknown".into());
                fail(format!("the generated function did not compile: {reason}"))
            })?;
        if open.len() != 2 * samples.len() {
            return Err(fail(
                "the generated contract examples did not compile".into(),
            ));
        }
        let needed = [root.policy.positive_examples, root.policy.negative_examples];
        let unproved: Vec<&str> = open.iter().flatten().map(String::as_str).collect();
        let mut examples = String::new();
        let mut derived = 0;
        let mut counts = [0; 2];
        for (side, minimum) in needed.into_iter().enumerate() {
            let minimum = minimum as usize;
            let chosen: Vec<&Sample> = samples
                .iter()
                .enumerate()
                .filter(|(i, _)| open[2 * i + side].is_none())
                .map(|(_, s)| s)
                .take(minimum.max(2 - side))
                .collect();
            if chosen.len() < minimum {
                let kind = ["admits", "forbids"][side];
                let failed: Vec<&str> = open
                    .iter()
                    .skip(side)
                    .step_by(2)
                    .flatten()
                    .map(String::as_str)
                    .collect();
                return Err(fail(format!("cannot publish {name} because its contract examples do not prove. The policy requires {minimum} `{kind}` examples, and the proof checker accepts {} of {} candidates. Open obligations: {}. Functions with one integer output have the widest support, so learning each output separately can help. Nothing was written", chosen.len(), samples.len(), failed.join("; "))));
            }
            for s in &chosen {
                examples.push_str(&if side == 0 {
                    target.admits(s)
                } else {
                    target.forbids(s)
                });
                derived += usize::from(!s.observed);
            }
            counts[side] = chosen.len();
        }
        let selected = json!({
            "source": "observations", "candidates": open.len(),
            "kept": counts[0] + counts[1], "admits": counts[0], "forbids": counts[1],
            "derived_from_formula": derived, "not_proved": unproved,
        });
        let mut add = |contract, ensures: &[String], examples: (&str, &Json)| {
            attempts.push(target.attempt(&root.snapshot, &draft, contract, ensures, examples));
        };
        if let Some(t) = teacher.as_ref().filter(|_| exact) {
            let d = &t.declared;
            if !d.ensures.is_empty() {
                if !d.examples.is_empty() {
                    let own: String = d
                        .examples
                        .iter()
                        .map(|e| format!("\nexample {}{e}", name.name))
                        .collect();
                    let count = d.examples.len();
                    let account = json!({
                        "source": "original", "candidates": count, "kept": count,
                        "derived_from_formula": 0, "not_proved": [],
                    });
                    add("formula+teacher", &d.ensures, (&own, &account));
                }
                add("formula+teacher", &d.ensures, (&examples, &selected));
            }
        }
        add("formula", &[], (&examples, &selected));
    }
    let attempts = attempts
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(fail)?;

    let subject = original.as_ref().map(review::subject);
    let check = |attempt: &Attempt, compared: bool| -> Result<Checked, Rejected> {
        let reporter = crate::Reporter::silent();
        let ctx = &trial(ctx, stage.path(), &reporter);
        let rejected = |reason: String, contract| Rejected { reason, contract };
        let stopped = |_| {
            let reason = reporter.first_error();
            rejected(reason.unwrap_or_else(|| "unknown".into()), true)
        };
        let snapshot = match &attempt.compared {
            Some(snapshot) if compared => snapshot,
            _ => &attempt.snapshot,
        };
        let package = compile(ctx, snapshot).map_err(stopped)?;
        let p = package.program();
        if target.existing && subject.as_ref() != Some(&review::subject(&package)) {
            return Err(rejected(
                "the edit changed the sealed interface".into(),
                true,
            ));
        }
        if let Some(t) = &teacher {
            let id = fit::measurable(p, &t.name).map_err(|e| rejected(e, true))?;
            if teacher_digest(p, id).as_ref() != Some(&t.identity) {
                let reason = "the edit changed the teacher's executable closure";
                return Err(rejected(reason.into(), true));
            }
        }
        // Look for open goals first. The rest of the check is slower.
        let mut functions = draft.functions.clone();
        let helper = draft.agreement.as_ref().filter(|_| compared);
        functions.extend(helper.map(|(name, _)| name.clone()));
        let proof = proof::attempt(ctx, &package, &functions).map_err(stopped)?;
        if proof.profile.is_some() && !proof.open.is_empty() {
            let own = helper.map(|(name, _)| format!("{name}#"));
            let contract = proof
                .open
                .iter()
                .any(|id| own.as_ref().is_none_or(|own| !id.starts_with(own)));
            let mut reason = format!("open obligations {}", proof.open.join(", "));
            if let Some(cause) = &proof.cause {
                write!(reason, ": {cause}").unwrap();
            }
            return Err(rejected(reason, contract));
        }
        compiler::check(ctx, &package).map_err(stopped)?;
        crate::commands::test::loaded(ctx, &package, false).map_err(|_| stopped(FAILURE))?;
        verify(p, &target, &models, [&found.train, &found.holdout])
            .map_err(|e| rejected(e, true))?;
        Ok(Checked {
            contract: attempt.contract,
            examples: attempt.examples.clone(),
            compared,
            snapshot: snapshot.clone(),
            package,
            proof,
        })
    };
    let mut best: Option<Checked> = None;
    let mut trace = Vec::new();
    let mut last = String::new();
    'search: for attempt in &attempts {
        // Try the comparison with the original first. Without a proof of it
        // the published package does not contain it.
        for compared in [true, false] {
            if compared && attempt.compared.is_none() {
                continue;
            }
            let mut record = json!({
                "contract": attempt.contract, "comparison": compared,
                "examples": attempt.examples["source"],
            });
            match check(attempt, compared) {
                Ok(checked) => {
                    record["obligations"] = json!(checked.proof.obligations);
                    record["proved"] = json!(checked.proof.proved);
                    trace.push(record);
                    best = Some(checked);
                    break 'search;
                }
                Err(e) => {
                    record["rejected"] = json!(e.reason);
                    trace.push(record);
                    last = e.reason;
                    if e.contract {
                        break;
                    }
                }
            }
        }
    }
    let Some(best) = best else {
        return Err(fail(format!(
            "no generated interface passed the checks. The last one was rejected: {last}. Nothing was written"
        )));
    };

    // The comparison relies on the original's contract, which therefore needs
    // its own proof.
    let mut proved = None;
    if let Some(t) = teacher.as_ref().filter(|_| best.compared) {
        let reporter = crate::Reporter::silent();
        let own = std::slice::from_ref(&t.name);
        if proof::attempt(&trial(ctx, stage.path(), &reporter), &best.package, own)?.complete() {
            proved = Some(bound);
        }
    }
    drop(stage);

    let holdout = (!found.holdout.rows.is_empty()).then(|| summary(&found.holdout, &held));
    let heads: Vec<Json> = found
        .models
        .iter()
        .zip(&target.layout.outputs)
        .zip(target.layout.output_paths())
        .map(|((c, ty), path)| {
            json!({
                "output": path, "type": type_name(ty), "family": c.family.name(),
                "size": c.size, "max_error": c.score.max_error.to_string(),
                "formula": describe_model(&c.model),
            })
        })
        .collect();
    let digest = |rows: &Data| {
        let text: Vec<Vec<String>> = rows
            .rows
            .iter()
            .zip(&rows.labels)
            .map(|(x, y)| x.iter().chain(y).map(ToString::to_string).collect())
            .collect();
        makoto_base::digest(
            makoto_base::DigestKind::Source,
            &serde_json::to_vec(&text).expect("decimal rows"),
        )
        .to_string()
    };
    let requires = teacher
        .as_ref()
        .is_some_and(|t| !t.declared.requires.is_empty());
    let scope = if requires {
        "every input of the declared types that satisfies requires"
    } else {
        "every input of the declared types"
    };
    let mut report = json!({
        "schema": "makoto.learn.exact.v1",
        "item": teacher.as_ref().map(|t| t.name.to_string()),
        "as": name.to_string(),
        "input_types": target.layout.inputs.iter().map(type_name).collect::<Vec<_>>(),
        "output_types": target.layout.outputs.iter().map(type_name).collect::<Vec<_>>(),
        "max_error": request.max_error.to_string(),
        "optimize": if request.accurate {"accuracy"} else {"size"},
        "models": heads,
        "empirical": {
            "training": summary(&found.train, &train),
            "holdout": holdout,
            "sampling": explored.sampling, "exhaustive": explored.exhaustive,
            "rounds": found.rounds, "counterexamples_added": found.counterexamples,
            "training_digest": digest(&found.train), "holdout_digest": digest(&found.holdout),
        },
        "formally_established": {
            "contract": best.contract,
            "complete": best.proof.complete(),
            "scope": scope,
            "profile": best.proof.profile,
            "obligations": best.proof.obligations, "proved": best.proof.proved,
            "open": best.proof.open,
            "package_assumptions": best.proof.assumptions,
            "examples": best.examples,
            "error_bound": proved.as_ref().map(ToString::to_string),
            "error_bound_status": if proved.is_some() {
                "proved for every output coordinate from both contracts"
            } else if best.compared {
                "not established, the original function's own contract is not proved"
            } else if teacher.as_ref().is_some_and(|t| t.declared.ensures.is_empty()) {
                "not established, the original function has no postcondition"
            } else {
                "not established"
            },
            "error_bound_item": proved.as_ref().and(draft.agreement.as_ref()).map(|(name, _)| name.to_string()),
        },
        "attempts": trace,
        "output_sources": best.package.inventory.tree,
        "review_digest": review::candidate(&best.package),
    });
    if let Some(pkg) = &original {
        report["input_sources"] = json!(pkg.inventory.tree);
    }
    if let Some(t) = &teacher {
        report["teacher_model"] = json!(format!("sha256:{}", t.identity));
    }
    if teacher.is_some() {
        let e = &mut report["empirical"];
        let usage = explored.usage;
        e["teacher_calls"] = json!(usage.calls);
        e["teacher_steps"] = json!(usage.steps);
        e["precondition_skips"] = json!(usage.skipped);
        e["boundary_queries"] = json!(found.boundary_queries);
        e["boundary_budget_exhausted"] = json!(found.exhausted);
    }
    if let Some(table) = &table {
        report["examples_digest"] = json!(table.digest);
    }
    let text = serde_json::to_string_pretty(&report).expect("decimal report") + "\n";
    publish(&destination, &best.snapshot, &text, None)
        .map_err(|e| fail(format!("could not publish {}: {e}", destination.display())))?;

    let r = ctx.reporter;
    if r.format() != Format::Human {
        r.record("learn", json!({"output": destination, "report": report}));
        return Ok(());
    }
    let mut out = format!(
        "{} → {name} using {}\n",
        teacher
            .as_ref()
            .map_or_else(|| "examples".to_owned(), |t| t.name.to_string()),
        describe_kind(worst(&found.models))
    );
    let line = |what: &str, data: &Data, s: &makoto_learn::exact::Score| {
        format!(
            "{what}: {} of {} inputs exact, maximum error {}, total error {}.\n",
            s.exact,
            data.rows.len(),
            s.max_error,
            s.total_error
        )
    };
    if explored.exhaustive {
        out.push_str(&line("All inputs", &found.train, &train));
    } else {
        out.push_str(&line("Training", &found.train, &train));
        if found.holdout.rows.is_empty() {
            out.push_str("Holdout: none, there are too few observations to set any aside.\n");
        } else {
            out.push_str(&line("Holdout", &found.holdout, &held));
        }
    }
    if best.proof.profile.is_none() {
        out.push_str("The package's own proof profile checked the contract. Run kamotsu prove to list its obligations.\n");
    } else if target.existing {
        writeln!(
            out,
            "Proved the declared contract of {name} ({} obligations). It does not state the generated formula.",
            best.proof.obligations
        )
        .unwrap();
    } else if best.proof.complete() {
        writeln!(
            out,
            "Proved for {scope}: the result equals the generated formula ({} obligations).",
            best.proof.obligations
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "Proof: {} of {} obligations accepted, so the contract is not established yet.",
            best.proof.proved, best.proof.obligations
        )
        .unwrap();
    }
    if let Some(kept) = best.examples["kept"].as_u64() {
        let all = best.examples["candidates"].as_u64().unwrap_or(kept);
        let failed = best.examples["not_proved"].as_array().map_or(0, Vec::len);
        let source = if best.examples["source"] == "original" {
            "from the original contract"
        } else {
            "from observations"
        };
        write!(
            out,
            "Contract examples: kept {kept} of {all} candidates {source}"
        )
        .unwrap();
        if failed != 0 {
            write!(out, ", {failed} did not prove").unwrap();
        }
        out.push_str(".\n");
    }
    match (&proved, &teacher) {
        (Some(b), Some(t)) => {
            writeln!(out, "Proved error bound against {}: {b}.", t.name).unwrap();
        }
        (None, Some(t)) => {
            let why = if t.declared.ensures.is_empty() {
                " A proof needs an `ensures` clause that states its result."
            } else {
                ""
            };
            writeln!(
                out,
                "Error bound against {}: not established. The errors above are measurements.{why}",
                t.name
            )
            .unwrap();
        }
        _ => {}
    }
    r.text(out);
    r.text(format!(
        "Checked package and learn.json written to {}\n",
        destination.display()
    ));
    Ok(())
}

fn worst(models: &[Candidate]) -> &Candidate {
    models
        .iter()
        .max_by_key(|c| c.size)
        .expect("one model per output")
}
