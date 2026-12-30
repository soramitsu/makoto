//! Offline input search and checked source synthesis from a teacher or labeled data.
//! Check the input package when present, freeze the target interface, then verify
//! each proposed body and compare its actual results with the observations.
//! Only the selected checked source bytes are published.
mod benchmark;
mod bit_tree;
#[cfg(test)]
mod cases;
mod data;
mod dynamic;
mod equivalence;
mod exact;
mod examples_data;
mod feature_emit;
mod fit;
mod generate;
mod graph_emit;
mod hidden_emit;
mod minimize;
mod numeric;
mod options;
mod proof;
mod recursive;
mod refine_search;
mod rows;
mod sequence;
mod shape;
mod structured;
mod synthesis;
mod warm_start;

pub use options::Options;

use super::{Ctx, FAILURE, SUCCESS};
use crate::native::WorkDir;
use crate::package::{frozen, graph};
use crate::{codes, compiler, prove, review, Format};
use fit::{function, teacher_digest, Fit};
use makoto_base::{Diagnostic, FileId, SourceMap, Span};
use makoto_core::QName;
use makoto_syntax::ast::ItemKind;
use ofuda::Snapshot;
use options::Source;
use serde_json::json;
use std::fs;
use std::io;
use std::path::Path;

const MAX_ATTEMPTS: usize = 16;

/// A trial changes one implementation and at most one companion. Keep the
/// other immutable buffers and their digests, but never inherit the proof
/// lock. Revalidate the complete list, including any newly introduced paths.
fn candidate_snapshot(
    base: &Snapshot,
    changes: impl IntoIterator<Item = (String, Vec<u8>)>,
) -> Result<Snapshot, makoto_base::Diagnostics> {
    let changes: Vec<_> = changes.into_iter().map(|(name, bytes)| (name, bytes.into())).collect();
    let unchanged = base.files()
        .filter(|(name, _)| !changes.iter().any(|(edited, _)| edited == name))
        .map(|(name, file)| (name.to_owned(), file.clone()));
    Snapshot::from_shared(unchanged.chain(changes.iter().cloned()), None)
}

#[test]
fn candidates_share_only_unchanged_files_and_drop_the_old_lock() {
    let base = Snapshot::from_files(
        [("src/a.mkt".into(), vec![1]), ("src/b.mkt".into(), vec![2])],
        Some(vec![9]),
    ).unwrap();
    let trial = candidate_snapshot(&base, [
        ("src/a.mkt".into(), vec![3]),
        ("src/a.spec.mkt".into(), vec![4]),
    ]).unwrap();
    assert_eq!(base.get("src/a.mkt").unwrap(), &[1]);
    assert_eq!(trial.get("src/a.mkt").unwrap(), &[3]);
    assert_eq!(trial.get("src/a.spec.mkt").unwrap(), &[4]);
    assert!(std::ptr::eq(base.get("src/b.mkt").unwrap(), trial.get("src/b.mkt").unwrap()));
    assert_eq!(base.lock().unwrap(), &[9]);
    assert_eq!(trial.lock(), None);
    assert!(candidate_snapshot(&base, [("src/../a.mkt".into(), vec![])]).is_err());
    assert!(candidate_snapshot(&base, [("src/A.mkt".into(), vec![])]).is_err());
    assert!(candidate_snapshot(&base, [
        ("src/b.mkt".into(), vec![]), ("src/b.mkt".into(), vec![]),
    ]).is_err());
}

fn refuse(ctx: &Ctx, message: impl Into<String>) -> i32 {
    ctx.reporter.diagnostic(
        &Diagnostic::error(codes::LEARN, Span::DUMMY, message),
        &SourceMap::new(),
    );
    FAILURE
}

/// Whether a labeled table gets its own library: when there is no source
/// package here, or when no target was named and this package has no module
/// for the default one.
fn standalone(ctx: &Ctx, target: &QName, implicit: bool) -> Result<bool, i32> {
    let absent = |file: &str| match ctx.root.join(file).symlink_metadata() {
        Ok(_) => Ok(false),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(true),
        Err(e) => Err(refuse(ctx, e.to_string())),
    };
    if absent("Kamotsu.toml")? && absent(crate::sources::LOCK_FILE)? {
        return Ok(true);
    }
    // An invalid package is reported when it is loaded.
    Ok(implicit
        && graph::discover(&ctx.root)
            .is_ok_and(|g| !g.nodes[&g.root].owned_modules().contains(&target.module)))
}

pub fn command(ctx: &Ctx, args: &[String]) -> Result<i32, String> {
    if let Some(mode @ ("--compare" | "--synthesize" | "--superoptimize")) =
        args.first().map(String::as_str)
    {
        return Ok(proof::compare(ctx, &args[1..], mode)
            .err()
            .unwrap_or(SUCCESS));
    }
    if let Some(flag @ ("--check-equivalence" | "--check-refinement")) =
        args.first().map(String::as_str)
    {
        return Ok(proof::replay(ctx, &args[1..], flag == "--check-refinement")
            .err()
            .unwrap_or(SUCCESS));
    }
    if args.iter().any(|flag| flag == "--evaluate") {
        return exact::evaluate(ctx, args);
    }
    if args.first().is_some_and(|flag| flag == "--inspect") {
        let [_, file] = args else {
            return Err("--inspect takes one file from --minimize --save".into());
        };
        return Ok(minimize::inspect(ctx, Path::new(file)));
    }
    if args.iter().any(|flag| flag == "--minimize") {
        let options = options::Minimize::parse(args)?;
        Ok(minimize::run(ctx, &options).err().unwrap_or(SUCCESS))
    } else {
        let options = Options::parse(args);
        if let Some(result) = exact::intercept(ctx, args, options.is_ok()) {
            return Ok(result.err().unwrap_or(SUCCESS));
        }
        Ok(run(ctx, &options?))
    }
}

pub fn run(ctx: &Ctx, options: &Options) -> i32 {
    learn(ctx, options).err().unwrap_or(SUCCESS)
}

struct Training<'a> {
    fit: Fit,
    teacher: Option<(&'a QName, String)>,
    examples_digest: Option<String>,
    addition: Option<generate::Addition>,
}

fn train<'a>(
    options: &'a Options,
    program: Option<&makoto_core::Program>,
    root: &graph::Node,
) -> Result<Training<'a>, String> {
    let existing = program.filter(|p| p.fns.iter().any(|f| f.name == options.target));
    if existing.is_some() && options.implicit_target {
        return Err(format!(
            "{} already exists. Choose a target explicitly with --as",
            options.target
        ));
    }
    let target = existing
        .map(|p| function(p, &options.target, &options.task))
        .transpose()?;
    match &options.source {
        Source::Teacher(name) => {
            if name == &options.target || name.module != options.target.module {
                return Err(
                    "choose two distinct functions in the same module owned by this package".into(),
                );
            }
            let p = program.expect("teacher has a package");
            let id = function(p, name, &options.task)?;
            let identity =
                teacher_digest(p, id).ok_or("cannot identify the teacher's executable closure")?;
            // Before a fresh function exists its parameter names and types
            // come from the checked teacher. Verification always resolves the
            // actual, distinct target in the edited program.
            let signature = target.unwrap_or(id);
            if matches!(options.task, options::Task::Lookup(_))
                && crate::certify::intrinsic_contract(p.func(id))
                    != crate::certify::intrinsic_contract(p.func(signature))
            {
                return Err("guarded lookup needs matching requires and ensures clauses".into());
            }
            let fit = if options.warm_start {
                if target.is_some() {
                    return Err(
                        "--warm-start needs a new function name to copy the search contract".into(),
                    );
                }
                Fit::WarmStart(Box::new(warm_start::WarmStart::train(
                    p, id, root, options,
                )?))
            } else {
                Fit::new(p, id, signature, options)?
            };
            let addition = target
                .is_none()
                .then(|| generate::from_teacher(root, name, options, &fit))
                .transpose()?;
            Ok(Training {
                fit,
                teacher: Some((name, identity)),
                examples_digest: None,
                addition,
            })
        }
        Source::Examples(path) => {
            let data = examples_data::read(path)?;
            let shape = if let Some(id) = target {
                let p = program.expect("target has a package");
                let shape = shape::Shape::with_inputs(p, id, id, None)?;
                data.check_types(&shape)?;
                shape
            } else {
                shape::Shape::scalars(&data.inputs, &data.outputs)?
            };
            let fit =
                numeric::Numeric::from_examples(shape, data.rows, data.labels, &options.task)?;
            let addition = target
                .is_none()
                .then(|| {
                    generate::from_examples(
                        options,
                        &fit,
                        &data.inputs,
                        &data.outputs,
                        &root.policy,
                    )
                })
                .transpose()?;
            Ok(Training {
                fit: Fit::Numeric(Box::new(fit)),
                teacher: None,
                examples_digest: Some(data.digest),
                addition,
            })
        }
    }
}

fn learn(ctx: &Ctx, options: &Options) -> Result<(), i32> {
    let fail = |message: String| refuse(ctx, message);
    let domain = options
        .equivalence
        .as_deref()
        .map(proof::domain)
        .transpose()
        .map_err(fail)?;
    let destination = options.out.clone().unwrap_or_else(|| {
        ctx.target()
            .join("learn")
            .join(format!("{}-{}", options.target.module, options.target.name))
    });
    check_output(&ctx.root, &destination)
        .map_err(|e| fail(format!("invalid output {}: {e}", destination.display())))?;

    // A table alone is sufficient. Keep the same compiler and publisher.
    let scratch = if matches!(options.source, Source::Examples(_))
        && standalone(ctx, &options.target, options.implicit_target)?
    {
        Some(generate::library(&options.target.module, false).map_err(|e| fail(e.to_string()))?)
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
        return Err(refuse(
            ctx,
            "learn needs an editable standalone package without dependencies or a pinned generator",
        ));
    }
    if !root.owned_modules().contains(&options.target.module) {
        return Err(refuse(ctx, "the target module must belong to this package"));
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
    let Training {
        fit,
        teacher,
        examples_digest,
        addition,
    } = train(options, original.as_ref().map(|pkg| pkg.program()), root).map_err(fail)?;
    // Freeze the intended sealed interface independently of candidate code.
    // Review pins still apply to the original and every compiled snapshot.
    let (template, subject) = if let Some(new) = &addition {
        let snapshot = new.append(&root.snapshot, &options.target).map_err(fail)?;
        let mut declared = graph.clone();
        declared
            .nodes
            .get_mut(&declared.root)
            .expect("root")
            .snapshot = snapshot.clone();
        let package = ctx
            .report_load(frozen::compile(directory, declared))
            .ok_or(FAILURE)?;
        (snapshot, review::subject(&package))
    } else {
        (
            root.snapshot.clone(),
            review::subject(original.as_ref().expect("existing target")),
        )
    };
    let native = options.native.unwrap_or(!matches!(&fit, Fit::Wide(_)));
    let mut choices = vec![];
    for ranks in fit.choices(native) {
        if let Some(optimization) = fit.optimization(&ranks, native) {
            choices.push((ranks.clone(), Some(optimization)));
        }
        choices.push((ranks, None));
    }
    choices.truncate(MAX_ATTEMPTS);
    let mut attempts = vec![];
    let check = |ctx: &Ctx, choice: &[usize], optimized: bool| {
        let fail = |message: String| refuse(ctx, message);
        let path = format!("src/{}.mkt", options.target.module);
        let bytes = template
            .get(&path)
            .ok_or_else(|| fail(format!("missing {path}")))?;
        let source = replace_body(
            bytes,
            &options.target,
            teacher.as_ref().map_or("", |(name, _)| name.name.as_str()),
            &fit,
            choice,
            optimized,
        )
        .map_err(fail)?;
        let snapshot = candidate_snapshot(&template, [(path, source.into_bytes())]).map_err(|errors| {
            ctx.diags(&errors, &SourceMap::new());
            FAILURE
        })?;
        let mut graph = graph.clone();
        graph.nodes.get_mut(&graph.root).expect("root").snapshot = snapshot.clone();
        let candidate = ctx
            .report_load(frozen::compile(directory, graph))
            .ok_or(FAILURE)?;
        let p = candidate.program();
        let target = function(p, &options.target, &options.task).map_err(fail)?;
        if subject != review::subject(&candidate) {
            return Err(refuse(ctx, "the edit changed the sealed interface"));
        }
        let teacher = teacher
            .as_ref()
            .map(|(name, identity)| {
                let id = function(p, name, &options.task).map_err(fail)?;
                if teacher_digest(p, id).as_ref() != Some(identity) {
                    return Err(refuse(
                        ctx,
                        "the edit changed the teacher's executable closure",
                    ));
                }
                Ok(id)
            })
            .transpose()?;
        super::test::loaded(ctx, &candidate, false).map_err(|stop| stop.status)?;
        let validation = match (&fit, teacher) {
            (Fit::Numeric(n), None) => n.validate(p, target, choice),
            (_, Some(id)) => fit.validate(p, id, target, choice),
            _ => unreachable!("only numeric models train on a labeled table"),
        }
        .map_err(fail)?;
        let certificate = domain
            .as_ref()
            .zip(teacher)
            .map(|(d, id)| proof::prove(p, id, target, d))
            .transpose()
            .map_err(fail)?;
        Ok((
            snapshot,
            candidate,
            validation,
            teacher,
            target,
            certificate,
        ))
    };
    // Speculative failures are selection data, not errors in the user's
    // original program. Report the last rejection normally if none pass.
    let reporter = crate::Reporter::silent();
    let trial_ctx = Ctx {
        root: ctx.root.clone(),
        request: ctx.request.clone(),
        reporter: &reporter,
    };
    let mut selected = None;
    let mut best = f64::INFINITY;
    let mut verified = false;
    for (i, (choice, optimization)) in choices.iter().enumerate() {
        let mut record = json!({"ranks":choice,"optimization":optimization,"accepted":false});
        if let Fit::WarmStart(w) = &fit {
            record["strategy"] = json!(w.strategy(choice));
        }
        let report_errors = i + 1 == choices.len() && !verified;
        let (snapshot, candidate, mut validation, teacher, target, certificate) = match check(
            if report_errors { ctx } else { &trial_ctx },
            choice,
            optimization.is_some(),
        ) {
            Ok(checked) => checked,
            Err(FAILURE) if !report_errors => {
                attempts.push(record);
                ctx.reporter
                    .status("Kamotsu", "candidate rejected during verification");
                continue;
            }
            Err(code) => {
                if !report_errors {
                    return Err(check(ctx, choice, optimization.is_some())
                        .err()
                        .unwrap_or(code));
                }
                return Err(code);
            }
        };
        verified = true;
        record["accepted"] = json!(true);
        if options.warm_start {
            record["teacher_steps"] = validation["teacher_steps"].clone();
            record["candidate_steps"] = validation["candidate_steps"].clone();
        }
        let time = if native {
            let mut timing = fit
                .measure(
                    candidate.program(),
                    teacher.expect("native selection needs a teacher"),
                    target,
                )
                .map_err(|message| {
                    refuse(ctx, format!("native selection failed: {message}"));
                    super::INFRASTRUCTURE
                })?;
            let time = timing["candidate_ns"]
                .as_f64()
                .filter(|x| x.is_finite() && *x > 0.0)
                .ok_or_else(|| refuse(ctx, "invalid native timing"))?;
            ctx.reporter.status(
                "Kamotsu",
                format!(
                    "verified candidate {} measured {time:.3} ns per call",
                    i + 1
                ),
            );
            if options.warm_start {
                let rows = validation["selection_rows"]
                    .as_array_mut()
                    .expect("selection rows");
                let series = timing
                    .as_object_mut()
                    .unwrap()
                    .remove("per_input")
                    .expect("per-input timing");
                for (row, measured) in rows.iter_mut().zip(series.as_array().unwrap()) {
                    row["native"] = measured.clone();
                }
            }
            record["native"] = timing;
            time
        } else if options.warm_start {
            validation["candidate_steps"]
                .as_f64()
                .expect("search steps")
        } else {
            0.0
        };
        // A verified warm start still has to beat the original search.
        let improves = !options.warm_start
            || if native {
                record["native"]["teacher_ns"]
                    .as_f64()
                    .is_some_and(|t| time < t)
            } else {
                time < validation["teacher_steps"]
                    .as_f64()
                    .expect("baseline steps")
            };
        attempts.push(record);
        if improves && time < best {
            best = time;
            selected = Some((i, choice, snapshot, candidate, validation, certificate));
        }
        if !native && !options.warm_start {
            break;
        }
    }
    let (winner, choice, snapshot, candidate, validation, certificate) =
        selected.ok_or_else(|| {
            refuse(
                ctx,
                if options.warm_start {
                    "no verified warm start improved the original search on the selection inputs"
                } else {
                    "no feasible architecture"
                },
            )
        })?;
    let goals = prove::generate_goals(&candidate).map_err(|d| {
        ctx.diags(&d, &candidate.map);
        super::exit_for(&d)
    })?;
    let model = fit.model(choice);
    let objective = match options.task {
        _ if options.warm_start => "time-to-target",
        options::Task::Approx { objective, .. } => objective.name(),
        _ => "latency",
    };
    let mut report = json!({
        "schema": "makoto.learn.v1",
        "as": options.target.to_string(),
        "optimize": objective, "model": model,"attempts":attempts,
        "selection":if native {"native"}else{"static"}, "selected_attempt":winner,
        "output_sources": candidate.inventory.tree,
        "review_digest": review::candidate(&candidate),
        "proof": {"obligations": goals.obligations.len(), "assumptions":goals.obligations.ledger.len()},
        "validation":validation,
    });
    if let Some(pkg) = &original {
        report["input_sources"] = json!(pkg.inventory.tree);
    }
    if let Some((name, identity)) = &teacher {
        report["item"] = json!(name.to_string());
        report["teacher_model"] = json!(format!("sha256:{identity}"));
    }
    if let Some(digest) = examples_digest {
        report["examples_digest"] = json!(digest);
    }
    if let Some(new) = &addition {
        report["generated_target"] = json!({"contract":new.contract});
    }
    if let Some(c) = &certificate {
        report["equivalence"] = c.clone();
    }
    let text = serde_json::to_string_pretty(&report).expect("simple fit report") + "\n";
    publish(&destination, &snapshot, &text, None)
        .map_err(|e| fail(format!("could not publish {}: {e}", destination.display())))?;
    let r = ctx.reporter;
    if r.format() == Format::Human {
        r.text(format!(
            "{} → {} using {}{}\n",
            teacher
                .as_ref()
                .map_or_else(|| "examples".to_string(), |(name, _)| name.to_string()),
            options.target,
            model["family"].as_str().unwrap_or("model"),
            model["divisor"]
                .as_u64()
                .map(|d| format!(" with divisor {d}"))
                .unwrap_or_default()
        ));
        match options.task {
            _ if options.warm_start => {
                r.text(format!(
                    "Learned {} seed on {} inputs. Kept the original guard and contract.\n\
                     Compared full searches on {} separate inputs. Fewer Core steps on {}, more on {}.\n",
                    model["seed"]["family"].as_str().unwrap_or("numeric"),
                    validation["seed"]["inputs"],
                    validation["selection_rows"].as_array().unwrap().len(),
                    validation["faster"], validation["slower"]
                ));
            }
            options::Task::Approx { .. } => {
                if let Some(probes) = validation.get("probes") {
                    r.text(format!(
                        "Adaptively queried {} of {} pool rows for fitting.\n",
                        validation["inputs"], probes["pool_size"]
                    ));
                }
                let scope = if teacher.is_none() {
                    "Measured on labeled examples only."
                } else if certificate.is_some() {
                    "Training validation."
                } else if validation["exhaustive"] == true {
                    "Exhaustive comparison."
                } else {
                    "Measured on samples only. The proof covers the declared contract."
                };
                r.text(format!(
                    "{} exact out of {} inputs, maximum error {}. {scope}\n",
                    validation["exact"], validation["inputs"], validation["max_error"]
                ));
            }
            options::Task::Lookup(_) => r.text(format!(
                "{} direct predictions out of {} training keys\nCompared {} queries over the first {} keys. The proof covers the declared contract.\n",
                validation["direct_hits"], validation["inputs"], validation["probe_queries"], validation["probe_keys"]
            )),
        }
        if let Some(c) = &certificate {
            r.text(format!("{}\n", proof::description(c)));
        }
        if teacher.is_some() {
            r.text(format!(
                "Interpreter steps on validation inputs: {} → {}.\n",
                validation["teacher_steps"], validation["candidate_steps"]
            ));
        }
        if native {
            let timing = &attempts[winner]["native"];
            let speedup = timing["speedup"].as_f64().unwrap_or(0.);
            let unit = if options.warm_start {
                "per call, averaged over input medians"
            } else {
                "per call in batches"
            };
            r.text(format!("Selected candidate {} at {best:.3} ns {unit} ({speedup:.2}× relative to teacher, {} cases).\n",winner+1,timing["rows"]));
        }
        r.text(format!(
            "Checked package and learn.json written to {}\n",
            destination.display()
        ));
    } else {
        r.record("learn", json!({"output":destination, "report":report}));
    }
    Ok(())
}

fn replace_body(
    bytes: &[u8],
    name: &QName,
    teacher: &str,
    fit: &Fit,
    choice: &[usize],
    optimized: bool,
) -> Result<String, String> {
    let mut source = std::str::from_utf8(bytes)
        .map_err(|e| e.to_string())?
        .to_owned();
    let (file, errors) =
        makoto_syntax::parse_file(FileId(0), makoto_syntax::FileRole::Impl, &source);
    if errors.has_errors() {
        return Err(format!("cannot parse implementation of {name}"));
    }
    let function = file
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Fn(f) if f.name.name == name.name && f.generics.is_none() => Some(f),
            _ => None,
        })
        .ok_or_else(|| format!("expected a non-generic definition of {name}"))?;
    let span = function
        .body
        .as_ref()
        .ok_or_else(|| format!("no body for {name}"))?
        .span;
    let body = fit.body(&function.params, teacher, choice, optimized)?;
    source.replace_range(span.lo as usize..span.hi as usize, &body);
    if let Some(helper) = fit.helper(choice)? {
        source = format!("{}\n\n{helper}\n", source.trim_end());
    }
    Ok(source)
}

// Publishing a directory at a previously absent input (e.g. Kamotsu.lock)
// would make the original package unreadable. Resolve existing parent links
// before checking the path, without creating anything under the input tree.
fn check_output(root: &Path, destination: &Path) -> io::Result<()> {
    let path = std::path::absolute(destination)?;
    if path.file_name().is_none() || fs::symlink_metadata(&path).is_ok() {
        return Err(io::Error::other("output must be a new directory"));
    }
    let mut parent = path.as_path();
    let existing = loop {
        match parent.canonicalize() {
            Ok(dir) => break dir,
            Err(e) if e.kind() == io::ErrorKind::NotFound && parent.file_name().is_some() => {
                parent = parent.parent().expect("a named component has a parent");
            }
            Err(e) => return Err(e),
        }
    };
    let resolved = existing.join(path.strip_prefix(parent).expect("ancestor"));
    if let Ok(relative) = resolved.strip_prefix(root.canonicalize()?) {
        if let Some(name) = relative.iter().next().and_then(|s| s.to_str()) {
            if [
                "src",
                "proofs",
                "Kamotsu.toml",
                "Kotowari.toml",
                "Kamotsu.lock",
                crate::sources::LOCK_FILE,
            ]
            .iter()
            .any(|input| name.eq_ignore_ascii_case(input))
            {
                return Err(io::Error::other("output would change the input package"));
            }
        }
    }
    Ok(())
}

fn publish(
    destination: &Path,
    source: &Snapshot,
    report: &str,
    extra: Option<(&'static str, &str)>,
) -> io::Result<()> {
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let stage = WorkDir::create(parent)?;
    let package = stage.path().join("candidate");
    for (name, file) in source.files() {
        let path = package.join(name);
        fs::create_dir_all(path.parent().expect("package-relative path"))?;
        fs::write(path, file.bytes())?;
    }
    fs::write(package.join("learn.json"), report)?;
    if let Some((name, data)) = extra {
        fs::write(package.join(name), data)?;
    }
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        use rustix::fs::{renameat_with, RenameFlags, CWD};
        renameat_with(CWD, package, CWD, destination, RenameFlags::NOREPLACE)?;
        Ok(())
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    fs::rename(package, destination)
}
