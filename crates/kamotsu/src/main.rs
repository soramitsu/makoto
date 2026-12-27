//! `kamotsu` binary (kotowari/05-toolchain.md §2).

use kamotsu::approval::{Expectation, Request, CLASS_NAMES};
use kamotsu::commands::{self, Ctx, USAGE};
use kamotsu::package::Replacement;
use kamotsu::proof_profile::Profile;
use kamotsu::report::{Format, Reporter};
use std::path::{Path, PathBuf};

const HELP: &str = concat!("\
kamotsu — the Makoto build tool (toolchain 0.1.0, stage S0)

usage: kamotsu [--classroom] [--message-format human|json] [--package <dir>] <command> [options]

  --classroom       add short examples and drawings to common diagnostics

commands:
  new <name>                         scaffold a binary package
  plan [--release] [--resolve-tools] [--emit <file> [--for check|build|test-native|release]]
                                     show selected sources, dependencies, build steps, the source
                                     plan digest and the approval digest of each command class
  why <package> [--all-paths]        trace dependency paths and their declarations
  why --rebuild <step>               explain a step in this root's latest build
  generate [--check | --inputs-digest]
                                     reproduce declared sources, check them, or print the input pin
  learn --examples FILE [--as MODULE::FN] [--max-error N] [--out NEW-DIR]
        [--architecture auto|constant|affine|tree|error-tree|boosted|relu|deep|scale|geometry|conic|radial]
        [--optimize latency|accuracy|size] [--selection static]
                                     fit labeled JSON rows [[x,y], ...] or [[[x0,x1],y], ...]
                                     defaults to model::predict and zero error on supplied rows
                                     without --as, creates a library unless this package has a
                                     model module
                                     quoted and larger integers select exact learning, see below
  learn --item MODULE::FN [--as MODULE::FN] [--max-error N] [--samples N | --inputs FILE]
        [--bounds JSON] [--probes N] [--architecture auto|constant|affine|polynomial|piecewise|table]
        [--optimize accuracy|size] [--out NEW-DIR]
                                     exact learning for BigInt, BigUint and integers beyond 32 bits
                                     in a 0.2 package, for --item and --examples
                                     needs no bounds, refuses any error unless --max-error allows it
                                     and reports the smallest budget it reached
  learn --evaluate --item MODULE::FN [--as MODULE::FN [--model DIR] [--max-error N]]
        (--input JSON-ROW | --inputs FILE)
                                     run a checked function on new inputs and print exact outputs
                                     --as compares it with a learned function from this package or
                                     from the saved package DIR, exit 1 above --max-error
  learn --item MODULE::FN --minimize [--probes N] [--at-most VALUE]
        [--bounds JSON | --inputs FILE] [--guide MODULE::FN] [--save FILE] [--resume FILE]
        [--expect-review DIGEST]
                                     search for a low measured output in up to N calls (default 64)
                                     BigInt and BigUint inputs and costs can exceed 128 bits
                                     quote large JSON coordinates, pass --at-most in plain decimal
                                     for big integers, null bounds default to the type's endpoints
                                     --save keeps every measurement, --resume adds up to N calls to
                                     a saved search, --guide proposes inputs from an approximation
  learn --inspect FILE               print the measurements and best result of a saved search
  learn --item MODULE::FN --warm-start [--as MODULE::FN] [--samples N | --inputs FILE]
        [--probes N] [--architecture NAME] [--max-error N] [--selection native|static] [--out NEW-DIR]
                                     learn the initial candidate for a threshold while loop
                                     supports u64, u128, std::uint::U256, BigInt and BigUint
                                     wide seeds use auto, affine or constant. Quote large inputs
                                     sample 256 rows by default, fit on a subset and compare
                                     complete searches on separate inputs by native per-input timing
                                     or static Core steps. Keep the original guard and contract
  learn --item MODULE::FN [--as MODULE::FN] --discover --samples N --max-error 0 [--out NEW-DIR]
                                     discover a computation graph from observed answers
  learn --item MODULE::FN [--as MODULE::FN] --learn-representation --samples N --max-error 0 [--out NEW-DIR]
                                     learn numeric coordinates with additional teacher queries
  learn --item MODULE::FN [--as MODULE::FN] --induce --samples N --max-error 0 [--out NEW-DIR]
        [--ranking size|learned|adaptive] [--counterexamples off|auto|opaque|bit|feedback|guided|exhaustive|boundary]
        [--probe-values FILE] [--probe-limit N]
                                     learn a Makoto expression from whole values and teacher queries
                                     opaque probes can use a JSON array of 1 to 64 distinct u64 values
                                     bit observes whether an odd number of the first 32 integer
                                     == or != tests had a smaller left operand
                                     feedback observes operand ordering at integer equality tests
                                     opaque, bit and feedback allow 65536 to 131072 additional teacher calls
  learn --item MODULE::FN [--as MODULE::FN] --learn-memory --samples N --max-error 0 [--out NEW-DIR]
                                     learn a memory model from whole values and teacher queries
  learn --item MODULE::FN [--as MODULE::FN] (--max-error N | --keys FILE)
        [--architecture auto|constant|affine|tree|error-tree|boosted|relu|deep|scale|geometry|conic|radial|bit-tree|gnn|fold] [--hops 1..8]
        [--hidden-width auto|1..4] [--output-length learned|sequence|stream|stop|predicate|function|generalize] [--stop-predicate MODULE::FN]
        [--prove-equivalent DOMAIN.json|all|all-success]
        [--samples N | --inputs FILE] [--probes N] [--probe-prior clipped | --probe-prior subunit [--probe-shift X,Y]]
        [--optimize latency|accuracy|size] [--selection native|static] [--out NEW-DIR] [--expect-review DIGEST]
                                     create MODULE::FN_learned by default, or use --as to
                                     name a new function or replace a declared body in the copy
                                     fit a model or guarded lookup, benchmark latency,
                                     replay proofs and write a separate package and learn.json
  learn --superoptimize (--semantic | --equivalence lean-full-state) --item MODULE::FN --as MODULE::FN
        --prove-equivalent all --inputs FILE [--tie-inputs FILE] --optimize latency --selection native
        [--opaque-callees] [--search-budget 1..128] [--confidence 95|99]
        [--compiler-profile release|auto] [--target native|HOST-ARCH] --out NEW-DIR
                                     expand proved schedules, confirm one winner on fresh paired runs,
                                     keep the original if the gain is uncertain and verify before publishing
  learn --synthesize (--semantic | --equivalence MODE) --item MODULE::FN --as MODULE::FN --prove-equivalent all
        --inputs FILE [--tie-inputs FILE] --optimize latency --selection native --out NEW-DIR
                                     prove each candidate with full-state or lean-full-state before timing
                                     and compare with the teacher under identical compiler flags
  learn --compare [--semantic | --equivalence MODE] --item MODULE::FN --as MODULE::FN --prove-equivalent DOMAIN.json|all|all-success --out NEW-DIR
        [--observe PATH ...] [--optimize latency --selection native --inputs FILE [--tie-inputs FILE]]
                                     compare existing checked functions and save a replayable proof
                                     MODE (all only): syntactic, structural, scalar, control-flow, loop,
                                     return-value, full-state (alias --semantic), lean-full-state or observational
                                     lean-full-state checks all mutable state with Lean 4.30.0 and leanchecker
                                     repeat --observe 0.field for observational mutable state
                                     native tuning requires full-state or lean-full-state and uses paired library timings
  learn --check-equivalence [--equivalence MODE [--observe PATH ...]]
                                     replay the recorded proof, optionally requiring an exact mode and paths
  learn --compare|--synthesize --item MODULE::FN --as MODULE::FN --prove-refinement MODE --out NEW-DIR
        [--predicate MODULE::FN ...] [--state-predicate INDEX=MODULE::FN ...]
        [--metric steps|branches|writes|nanoseconds|memory_bytes|allocations|io_bytes ...]
        [--deadline STEPS [--deadline-policy meet|improve]] [--resources FILE] [--use-contracts]
        [--laws preorder|partial-order|total-preorder|total-order] [--via MODULE::FN ...]
        [--expect-policy HEX] [--optimize latency --selection native --inputs FILE]
        [--max-ns BATCH_AVERAGE] [--max-call-ns N] [--max-allocations N] [--max-memory-bytes N] [--max-io-bytes N]
                                     behavioral or strict requires a result or mutable predicate
                                     cost checks one metric (default steps), timed requires a deadline on every input
                                     pareto requires distinct objectives and a strict gain
                                     unspecified mutable arguments must match exactly
  learn --check-refinement [--expect-policy HEX] [--prove-refinement MODE ...]
                                     replay the recorded proof, pin reviewed policies with --expect-policy
  fetch [--catalog <sources.toml>] [--root <name>] [--online]
                                     import exact Git pins into a source control directory
  registry digest <index.toml>       print the canonical digest of a local registry snapshot
  registry diff <old> <new>          show additions, changed notices and rewritten registry records
  fetch --index <file> [--root <name>] [--version <range>] [--expect-index <digest>]
                      [--previous-index <old>] [--pin NAME=VERSION]... [--online]
                                     select the manifest root and its registry dependencies, or
                                     use --root and --version in a separate pinned control directory
  update <package>... (--catalog <file> | --index <file> [--expect-index <digest>]
                                     [--previous-index <old>] [--pin NAME=VERSION]...)
                   (--preview | --apply <proposal-digest>) [--cert-dir <dir>] [--online]
                                     review or apply a change to the pins of the named
                                     packages; every other locked pin is held
  update [<package>...] --index <file> [--expect-index <digest>] [--previous-index <old>]
                   [--pin NAME=VERSION]... (--preview | --apply <proposal-digest>)
                   [--cert-dir <dir>] [--online]
                                     in an editable root: reconcile the lock with the editable
                                     manifests' requests and move the named packages; a pin
                                     moves only when named or excluded by a declaration
  bundle export <new-dir>            export the complete pinned source closure
  bundle verify <dir> [--expect-source-lock <digest>]
                                     rehash a portable bundle and regenerate its linked Core
",
    // -- compat (milestone 8, package C) --
    "  compat --from <old> --to <new> [--subject <name>] [--cert-dir <dir> | --replay <record.json>]
                                     compare two local source closures, issue a compatibility
                                     certificate or replay its supplied evidence
",
    // -- end compat --
    "  review [--write FILE]              show sealed interface digests and optionally export the bytes to sign
  check                              check the package and prove its obligations
  check --strict-dependencies        also measure R14 over every package of the graph as if each
                                     had opted in: undeclared references and private exposures
  prove [--native-proofs|--lean-proofs] [--item <module::item>] [--export <dir>] [--report <file>]
                                     produce evidence, replay it with Saniwa, update the lock
  build [--explain-performance]      prove and build with runtime safety checks retained
                                     explain source-level copies and native optimizations
  proof-coverage [--report <file>]   measure native proof replay without updating the lock
  build --release [--locked] [--native-proofs|--lean-proofs] [--explain-performance]
                                     publish the immutable generation and show its path and target/release.
                                     The source lock selects the Ofuda version: a pinned root ships
                                     <name>.sources (2); an editable root binds its format 3 lock (3)
  run [<interpreter options>]        prove and execute in the reference interpreter
  test [--native [--sanitize]] [--coverage | --coverage-report <file>] [<interpreter options>]
                                     prove and run #[test]s and spec examples
                                     --coverage writes target/coverage/lcov.info
                                     --sanitize also builds the native tests with ASan and TSan
  interpreter options (0.2):         --sched-seed <S> (default 0), --alloc-fail-at <N> or
                                     --alloc-fail-seed <S>, --world <file.json>
  test --bounds [--index <file> [--expect-index <digest>]] [--pin NAME=VERSION]...
                                     check and test at the floor of each direct registry range
                                     of the root, then at all floors together; each case's lock is
                                     kept under target/kamotsu/bounds/v1/ and neither active lock
                                     changes. A root without ranges takes no --index
  fmt [--check]                      format the sources (Misogi)
  lint [--deny-division]             Harae lints. Also flag executable / and % throughout the
                                     linked Core program with --deny-division (no timing guarantee)
  verify <ofuda> <artifact> [--policy <file>] [--reviews DIR] [--expect-source-lock <digest>]
                                     independent re-verification of a release. Run version 3 in the
                                     root whose Kamotsu.sources.lock it binds; other locks are refused
  explain <obligation-id>            an obligation in source terms and in the logic
  audit                              capability use and the assumption ledger (Komainu)
  audit --index <file> [--expect-index <digest>]
                                     also check locked releases for yanks and advisories

build and plan accept --workspace [--member <path>]... to select roots from
Kamotsu.workspace.toml. Both accept --locked and proof profile flags with --release.
Rebuild steps: check, goals, search, replay, native, policy, publish.

local replacement (plan, why <package>, check, build, test, run; never a release):
  --replace <name>=<dir>             select the source library in <dir> for every declaration
                                     of <name> in this root (repeatable); total or refused.
                                     Never writes Kamotsu.lock or Kamotsu.sources.lock.
specification review:
  --expect-review <digest>           pin the sealed specification for review, check, build or verify
  --policy FILE --reviews DIR        build --release and verify require a trusted Ed25519 review
                                     for --workspace use DIR/<review digest hex>/<key hex>.sig
  --unreviewed                       local rehearsal only, if every policy permits zero reviews
plan approval (plan, check, build, build --release, test, run):
  --expect-plan <digest>             refuse before any build step unless this command's
                                     approval digest (printed by `kamotsu plan`) is <digest>
  --plan-file <file>                 a record from `plan --emit`; it must recompute to the
                                     approved digest and then names every changed input

Release publication reuses identical generations, refuses divergent ones, and keeps
the preceding generation when switching target/release.
Registry path declarations need a held version, a range from the root, or an exact
operator pin. The root has its own version request. With an existing lock, --previous-index
checks the full history. Otherwise fetch and update check only the locked records.
Missing sources require acquisition, and authentication failures stop resolution.
Fetch and update report candidates bypassed after verification. Preview labels downgrades.
A preview labels each changed package certified compatible, certified incompatible or
unchecked from the certificates under --cert-dir (default target/kamotsu/compat/v1 of the
control directory). With [updates] require_certified = true in the root's Kotowari.toml,
--apply needs every changed package certified compatible.

exit status: 0 success; 1 refused or failed; 2 usage; 3 infrastructure unavailable or
inconclusive; 4 (verify) source-proof replay passed, native checks pending.
");

fn main() {
    std::process::exit(real_main(std::env::args().skip(1).collect()));
}

fn usage(msg: &str) -> i32 {
    eprintln!("error[K0001]: {msg}\n\n{HELP}");
    USAGE
}

/// Options of `plan` that are not in the plan.
#[derive(Default)]
struct PlanExtras {
    emit: Option<PathBuf>,
    class: Option<String>,
    resolve_tools: bool,
}

/// Remove the replacement, approval and plan-output options from `args`.
fn plan_flags(command: &str, args: &[String]) -> Result<(Request, PlanExtras, Vec<String>), i32> {
    let mut request = Request::default();
    let mut extras = PlanExtras::default();
    let mut expected = None;
    let mut plan_file = None;
    let mut rest = Vec::new();
    let mut it = args.iter();
    let value = |it: &mut std::slice::Iter<'_, String>, flag: &str| -> Result<String, i32> {
        match it.next() {
            Some(v) if !v.is_empty() && !v.starts_with("--") => Ok(v.clone()),
            _ => Err(usage(&format!("{flag} takes a value"))),
        }
    };
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--replace" => {
                let text = value(&mut it, "--replace")?;
                request.replace.push(Replacement::parse(&text).map_err(|e| usage(&e))?);
            }
            "--expect-review" => {
                let id = value(&mut it, arg)?.parse().map_err(|_| usage("--expect-review requires a sha256 digest"))?;
                if request.expected_review.replace(id).is_some() {
                    return Err(usage("supply --expect-review once"));
                }
            }
            "--unreviewed" if !request.unreviewed => request.unreviewed = true,
            "--unreviewed" => return Err(usage("supply --unreviewed once")),
            "--reviews" => {
                if request.reviews.replace(PathBuf::from(value(&mut it, arg)?)).is_some() {
                    return Err(usage("supply --reviews once"));
                }
            }
            "--policy" if command == "build" => {
                if request.release_policy.replace(PathBuf::from(value(&mut it, arg)?)).is_some() {
                    return Err(usage("supply --policy once"));
                }
            }
            "--expect-plan" => {
                let digest = value(&mut it, "--expect-plan")?
                    .parse()
                    .map_err(|_| usage("--expect-plan requires a sha256 digest"))?;
                if expected.replace(digest).is_some() {
                    return Err(usage("supply --expect-plan once"));
                }
            }
            "--plan-file" => {
                if plan_file.replace(PathBuf::from(value(&mut it, "--plan-file")?)).is_some() {
                    return Err(usage("supply --plan-file once"));
                }
            }
            "--emit" => {
                if extras.emit.replace(PathBuf::from(value(&mut it, "--emit")?)).is_some() {
                    return Err(usage("supply --emit once"));
                }
            }
            "--for" => {
                let class = value(&mut it, "--for")?;
                if !CLASS_NAMES.contains(&class.as_str()) {
                    return Err(usage(&format!("--for takes one of {}", CLASS_NAMES.join(", "))));
                }
                if extras.class.replace(class).is_some() {
                    return Err(usage("supply --for once"));
                }
            }
            "--resolve-tools" => extras.resolve_tools = true,
            _ => rest.push(arg.clone()),
        }
    }
    match (expected, plan_file) {
        (None, Some(_)) => return Err(usage("--plan-file requires --expect-plan")),
        (Some(digest), plan_file) => request.expect = Some(Expectation { digest, plan_file }),
        (None, None) => {}
    }
    Ok((request, extras, rest))
}

/// `--replace` with a command that would record, publish or acquire sources.
fn replace_refused(command: &str) -> i32 {
    eprintln!(
        "error[K0006]: --replace cannot be used with `kamotsu {command}`: a replaced plan is never \
         proved into Kamotsu.lock, released, fetched, updated or bundled. Use --replace with plan, \
         why, check, build, test or run, and make the change in the source selection instead."
    );
    USAGE
}

/// Check which commands take the options [`plan_flags`] removed.
fn check_plan_flags(command: &str, args: &[String], request: &Request, extras: &PlanExtras) -> Result<(), i32> {
    let has = |flag: &str| args.iter().any(|a| a == flag);
    let workspace = has("--workspace");
    if request.expected_review.is_some() && (workspace || !matches!(command, "review" | "check" | "build" | "verify" | "learn")) {
        return Err(usage("--expect-review applies to review, check, build, verify or learn for one package"));
    }
    if request.unreviewed && (request.reviews.is_some() ||
        !(command == "verify" || command == "build" && has("--release"))) {
        return Err(usage("--unreviewed applies only to build --release or verify without --reviews"));
    }
    if (request.reviews.is_some() || request.release_policy.is_some()) &&
        !(command == "verify" || command == "build" && has("--release")) {
        return Err(usage("supply review signatures and policy to build --release or verify"));
    }
    if !request.replace.is_empty() {
        match command {
            "plan" | "check" | "test" | "run" => {}
            "why" if !has("--rebuild") => {}
            "why" => return Err(usage("--replace does not apply to `why --rebuild`, which explains a recorded build")),
            "build" if has("--release") => return Err(replace_refused("build --release")),
            "build" => {}
            "prove" | "fetch" | "update" | "bundle" => return Err(replace_refused(command)),
            other => return Err(usage(&format!("--replace does not apply to `kamotsu {other}`"))),
        }
        if workspace {
            return Err(usage("--replace selects packages within one root and cannot be used with --workspace"));
        }
    }
    if request.expect.is_some() {
        if !matches!(command, "plan" | "check" | "build" | "test" | "run") {
            return Err(usage(&format!("--expect-plan does not apply to `kamotsu {command}`")));
        }
        if workspace {
            return Err(usage("--expect-plan approves the plan of one root and cannot be used with --workspace"));
        }
    }
    let plan_only = extras.emit.is_some() || extras.class.is_some() || extras.resolve_tools;
    if plan_only && command != "plan" {
        return Err(usage("--emit, --for and --resolve-tools are options of `kamotsu plan`"));
    }
    if extras.class.is_some() && extras.emit.is_none() {
        return Err(usage("--for selects the command class of --emit"));
    }
    if extras.emit.is_some() && workspace {
        return Err(usage("--emit writes the plan of one root and cannot be used with --workspace"));
    }
    match extras.class.as_deref() {
        Some("release") if !has("--release") => return Err(usage("--for release requires --release")),
        Some(class) if class != "release" && has("--release") => {
            return Err(usage(&format!("a --release plan approves only `build --release`; use --for release, not --for {class}")))
        }
        _ => {}
    }
    Ok(())
}

fn plan_or_build(ctx: &Ctx, command: &str, args: &[String], extras: &PlanExtras) -> i32 {
    let mut release = false;
    let mut locked = false;
    let mut profile = None;
    let mut explain_performance = false;
    let mut workspace = false;
    let mut members = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--release" => release = true,
            "--locked" => locked = true,
            "--workspace" => workspace = true,
            "--explain-performance" if command == "build" && !explain_performance => explain_performance = true,
            "--member" => match args.next() {
                Some(path) if !path.is_empty() && !path.starts_with('-') => members.push(path.clone()),
                _ => return usage("--member takes a declared workspace member path"),
            },
            flag @ ("--native-proofs" | "--lean-proofs") => {
                let value = if flag == "--native-proofs" { Profile::Linear } else { Profile::Lean };
                if profile.replace(value).is_some() {
                    return usage("select a single proof profile");
                }
            }
            other => return usage(&format!("unexpected `{other}` for `kamotsu {command}`")),
        }
    }
    if !release && (locked || profile.is_some()) {
        return usage("proof profiles and --locked require --release");
    }
    if !workspace && !members.is_empty() {
        return usage("--member requires --workspace");
    }
    let run = |root: &Ctx| match command {
        "plan" => commands::plan::run_requested(
            root,
            &commands::plan::PlanOptions {
                release,
                locked,
                profile,
                emit: extras.emit.clone(),
                class: extras.class.clone(),
                resolve_tools: extras.resolve_tools,
            },
        ),
        _ if release => kamotsu::release::run_with_report(root, locked, profile, explain_performance),
        _ => commands::build::run_with_report(root, explain_performance),
    };
    if workspace {
        commands::workspace::run(ctx, &members, run)
    } else {
        run(ctx)
    }
}

fn source_command(ctx: &Ctx, command: &str, args: &[String]) -> i32 {
    use kamotsu::sources::{bundle, commands};
    if command == "registry" {
        return match args {
            [op, path] if op == "digest" => commands::index_digest(ctx, Path::new(path)),
            [op, old, new] if op == "diff" => commands::index_diff(ctx, Path::new(old), Path::new(new)),
            _ => usage("use registry digest <index.toml> or registry diff <old> <new>"),
        };
    }
    if command == "bundle" {
        return match args {
            [op, path] if op == "export" => bundle::export(ctx, Path::new(path)),
            [op, path] if op == "verify" => bundle::verify(ctx, Path::new(path), None),
            [op, path, flag, value] if op == "verify" && flag == "--expect-source-lock" => match value.parse() {
                Ok(digest) => bundle::verify(ctx, Path::new(path), Some(digest)),
                Err(_) => usage("--expect-source-lock requires a sha256 digest"),
            },
            _ => usage("use bundle export <new-dir> or bundle verify <dir> [--expect-source-lock <digest>]"),
        };
    }
    let mut args = args.iter().map(String::as_str);
    let mut catalog = None;
    let mut index = None;
    let mut expected_index = None;
    let mut previous_index = None;
    let mut pins = std::collections::BTreeMap::new();
    let mut requirement = None;
    let mut online = false;
    let mut root = None;
    let mut preview = false;
    let mut apply = None;
    // The packages an update may move, fixed here before any source is read.
    let mut packages = std::collections::BTreeSet::new();
    // -- compatibility labels (milestone 8, package D) --
    let mut cert_dir = None;
    // -- end compatibility labels --
    fn value<'a>(args: &mut impl Iterator<Item = &'a str>) -> Option<&'a str> {
        args.next().filter(|s| !s.is_empty() && !s.starts_with('-'))
    }
    while let Some(arg) = args.next() {
        match arg {
            "--online" if command != "audit" && !online => online = true,
            "--preview" if command == "update" && !preview => preview = true,
            "--catalog" if command != "audit" && catalog.is_none() => match value(&mut args) {
                Some(s) => catalog = Some(Path::new(s)),
                None => return usage("--catalog takes a file"),
            },
            "--index" if index.is_none() => match value(&mut args) {
                Some(s) => index = Some(Path::new(s)),
                None => return usage("--index takes a file"),
            },
            "--previous-index" if command != "audit" && previous_index.is_none() => match value(&mut args) {
                Some(s) => previous_index = Some(Path::new(s)),
                None => return usage("--previous-index takes the snapshot recorded in the existing lock"),
            },
            "--pin" if command != "audit" => {
                let Some((name, version)) = value(&mut args).and_then(|s| s.split_once('=')) else {
                    return usage("--pin requires NAME=VERSION");
                };
                if !ofuda::names::is_package_name(name) || !ofuda::names::is_version(version) {
                    return usage("--pin requires a package name and an exact MAJOR.MINOR.PATCH version");
                }
                if pins.insert(name.to_owned(), version.to_owned()).is_some_and(|v| v != version) {
                    return usage(&format!("conflicting --pin versions for {name}"));
                }
            }
            "--expect-index" if expected_index.is_none() => match value(&mut args).and_then(|s| s.parse().ok()) {
                Some(digest) => expected_index = Some(digest),
                None => return usage("--expect-index requires a sha256 digest"),
            },
            "--version" if command == "fetch" && requirement.is_none() => match value(&mut args) {
                Some(range) => requirement = Some(range),
                None => return usage("--version takes a root version range"),
            },
            "--root" if command == "fetch" && root.is_none() => match value(&mut args) {
                Some(s) => root = Some(s),
                None => return usage("--root takes a package name"),
            },
            "--apply" if command == "update" && apply.is_none() => match value(&mut args) {
                Some(s) => apply = Some(s),
                None => return usage("--apply takes the reviewed proposal digest"),
            },
            // -- compatibility labels (milestone 8, package D) --
            "--cert-dir" if command == "update" && cert_dir.is_none() => match value(&mut args) {
                Some(s) => cert_dir = Some(Path::new(s)),
                None => return usage("--cert-dir takes a directory"),
            },
            // -- end compatibility labels --
            name if command == "update" && !name.starts_with('-') => {
                if !packages.insert(name.to_owned()) {
                    return usage(&format!("`{name}` is named twice; name each package to update once"));
                }
            }
            _ => return usage(&format!("unexpected argument `{arg}` for `{command}`")),
        }
    }
    let source = match (catalog, index) {
        (Some(_), Some(_)) => return usage("choose one of --catalog and --index"),
        (_, None) if expected_index.is_some() || previous_index.is_some() || requirement.is_some() || !pins.is_empty() => {
            return usage("--expect-index, --previous-index, --version and --pin require --index");
        }
        (_, Some(path)) => Some(commands::SourceFile::Index {
            path, expected: expected_index, previous: previous_index, pins: &pins,
        }),
        (path, _) => path.map(commands::SourceFile::Catalog),
    };
    if command == "audit" {
        match index {
            Some(path) => kamotsu::commands::audit::run_with_index(ctx, path, expected_index),
            None => kamotsu::commands::audit::run(ctx),
        }
    } else if command == "fetch" {
        commands::fetch_from(ctx, source, root, requirement, online)
    } else {
        // An editable root may name no package: its manifests can change the selection.
        let editable = kamotsu::sources::has_editable_lock(&ctx.root);
        match (packages.is_empty() && !editable, source, preview, apply) {
            (false, Some(source), true, None) => commands::update_from(ctx, &packages, source, None, cert_dir, online),
            (false, Some(source), false, Some(digest)) => commands::update_from(ctx, &packages, source, Some(digest), cert_dir, online),
            _ if editable => usage("update of an editable root takes optional packages, --index <file> and exactly one of --preview or --apply <digest>"),
            _ => usage("update takes one or more packages, a catalog or index, and exactly one of --preview or --apply <digest>"),
        }
    }
}

// -- compat (milestone 8, package C) --
fn compat(ctx: &Ctx, args: &[String]) -> i32 {
    let (mut from, mut to, mut subject, mut directory, mut replay) = (None, None, None, None, None);
    let mut args = args.iter().map(String::as_str);
    while let Some(flag) = args.next() {
        let slot = match flag {
            "--from" => &mut from,
            "--to" => &mut to,
            "--subject" => &mut subject,
            "--cert-dir" => &mut directory,
            "--replay" => &mut replay,
            _ => return usage(&format!("unexpected argument `{flag}` for `kamotsu compat`")),
        };
        let Some(value) = args.next().filter(|s| !s.is_empty() && !s.starts_with('-')) else {
            return usage(&format!("{flag} takes a value"));
        };
        if slot.replace(value).is_some() {
            return usage(&format!("supply {flag} once"));
        }
    }
    let (Some(from), Some(to)) = (from, to) else { return usage("compat requires --from OLD and --to NEW") };
    if directory.is_some() && replay.is_some() {
        return usage("choose one of --cert-dir and --replay");
    }
    kamotsu::compat::run(ctx, Path::new(from), Path::new(to), subject, directory.map(Path::new), replay.map(Path::new))
}
// -- end compat --

fn test(ctx: &Ctx, args: &[String]) -> i32 {
    let mut native = false;
    let mut coverage = None;
    let mut options = commands::test::Options::default();
    let mut seen = Vec::new();
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match options.interp.accept(arg, &mut args, &mut seen) {
            Ok(true) => continue,
            Ok(false) => {}
            Err(message) => return usage(&message),
        }
        match arg {
            "--native" => native = true,
            "--sanitize" => options.sanitize = true,
            "--coverage" if coverage.is_none() => {
                coverage = Some(ctx.target().join("coverage/lcov.info"));
            }
            "--coverage-report" if coverage.is_none() => {
                let Some(path) = args.next().filter(|s| !s.is_empty() && !s.starts_with('-')) else {
                    return usage("--coverage-report requires a file");
                };
                coverage = Some(PathBuf::from(path));
            }
            "--coverage" | "--coverage-report" => return usage("supply one coverage output"),
            other => return usage(&format!("unexpected argument `{other}` for `kamotsu test`")),
        }
    }
    if options.sanitize && !native {
        return usage("--sanitize builds the native tests and needs --native");
    }
    commands::test::run_with_options(ctx, native, coverage.as_deref(), &options)
}

/// `kamotsu run [<interpreter options>]`.
fn run(ctx: &Ctx, args: &[String]) -> i32 {
    let mut options = commands::interp::InterpOptions::default();
    let mut seen = Vec::new();
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match options.accept(arg, &mut args, &mut seen) {
            Ok(true) => {}
            Ok(false) => return usage(&format!("unexpected argument `{arg}` for `kamotsu run`")),
            Err(message) => return usage(&message),
        }
    }
    commands::run::run_with(ctx, &options)
}

/// `kamotsu test --bounds [--index FILE [--expect-index DIGEST]] [--pin NAME=VERSION]...`.
fn test_bounds(ctx: &Ctx, args: &[String]) -> i32 {
    if !ctx.request.replace.is_empty() {
        return usage("--replace cannot be used with `test --bounds`, which tests the root's own selection at its floors");
    }
    if ctx.request.expect.is_some() {
        return usage("--expect-plan and --plan-file do not apply to `test --bounds`, whose cases select sources no plan names");
    }
    let mut options = kamotsu::bounds::Options::default();
    let mut bounds = false;
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--bounds" if !bounds => bounds = true,
            "--native" => return usage("--native cannot be used with --bounds"),
            "--workspace" | "--member" => return usage("`test --bounds` tests one root and takes no workspace selection"),
            "--index" if options.index.is_none() => match args.next().filter(|s| !s.is_empty() && !s.starts_with('-')) {
                Some(path) => options.index = Some(PathBuf::from(path)),
                None => return usage("--index takes a file"),
            },
            "--expect-index" if options.expect_index.is_none() => match args.next().and_then(|s| s.parse().ok()) {
                Some(digest) => options.expect_index = Some(digest),
                None => return usage("--expect-index requires a sha256 digest"),
            },
            "--pin" => {
                let Some((name, version)) = args.next().and_then(|s| s.split_once('=')) else {
                    return usage("--pin requires NAME=VERSION");
                };
                if !ofuda::names::is_package_name(name) || !ofuda::names::is_version(version) {
                    return usage("--pin requires a package name and an exact MAJOR.MINOR.PATCH version");
                }
                if options.pins.insert(name.to_owned(), version.to_owned()).is_some_and(|v| v != version) {
                    return usage(&format!("conflicting --pin versions for {name}"));
                }
            }
            other => return usage(&format!("unexpected argument `{other}` for `kamotsu test --bounds`")),
        }
    }
    if options.index.is_none() && (options.expect_index.is_some() || !options.pins.is_empty()) {
        return usage("--expect-index and --pin require --index");
    }
    commands::test::bounds(ctx, &options)
}

fn real_main(args: Vec<String>) -> i32 {
    let mut format = Format::Human;
    let mut classroom = false;
    let mut package = PathBuf::from(".");
    let mut rest: Vec<String> = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--classroom" if !classroom => classroom = true,
            "--classroom" => return usage("supply --classroom once"),
            "--message-format" => match it.next().as_deref() {
                Some("json") => format = Format::Json,
                Some("human") => format = Format::Human,
                _ => return usage("--message-format takes `human` or `json`"),
            },
            "--package" => match it.next() {
                Some(p) => package = PathBuf::from(p),
                None => return usage("--package takes a directory"),
            },
            // A bare `help` is the command only in the command position; after a command it
            // is an operand, such as `--cert-dir help` or a package named `help`.
            "-h" | "--help" | "help" if a != "help" || rest.is_empty() => {
                print!("{HELP}");
                return commands::SUCCESS;
            }
            "--version" if rest.first().is_some_and(|cmd| cmd == "fetch") => rest.push(a),
            "-V" | "--version" => {
                println!("kamotsu {} (stage S0, build {})", kamotsu::identity::MAKOTO_VERSION, kamotsu::identity::build_digest());
                return commands::SUCCESS;
            }
            _ => rest.push(a),
        }
    }
    let Some(command) = rest.first().cloned() else { return usage("no command given") };
    let (request, extras, args) = match plan_flags(&command, &rest[1..]) {
        Ok(parsed) => parsed,
        Err(code) => return code,
    };
    if let Err(code) = check_plan_flags(&command, &args, &request, &extras) {
        return code;
    }
    let args = &args[..];
    let reporter = Reporter::new(format).with_classroom(classroom);
    let reporter = if command == "run" { reporter.with_json_on_stderr() } else { reporter };
    let root = std::fs::canonicalize(&package).unwrap_or(package);
    let ctx = Ctx { request, ..Ctx::new(root, &reporter) };
    // [0.2] A 0.2 package asking for a 0.1 proof profile is refused before any build step
    // (O0920; ch. 05 §11.1): nothing is written, not even the build history.
    if matches!(command.as_str(), "plan" | "check" | "build" | "prove" | "test" | "run" | "proof-coverage" | "learn") {
        if let Some(status) = commands::refuse_profile_01(&ctx) {
            return status;
        }
    }
    let flags = |allowed: &[&str]| -> Result<Vec<String>, i32> {
        let mut positional = Vec::new();
        for a in args {
            if a.starts_with("--") && !allowed.contains(&a.as_str()) {
                return Err(usage(&format!("unknown option `{a}` for `kamotsu {command}`")));
            }
            positional.push(a.clone());
        }
        Ok(positional)
    };
    match command.as_str() {
        // -- compat (milestone 8, package C) --
        "compat" => compat(&ctx, args),
        // -- end compat --
        "review" => match args {
            [] => kamotsu::review::run(&ctx, None),
            [flag, path] if flag == "--write" && !path.starts_with('-') && !path.is_empty() =>
                kamotsu::review::run(&ctx, Some(Path::new(path))),
            _ => usage("use review [--write FILE] [--expect-review DIGEST]"),
        },
        "learn" => match commands::learn::command(&ctx, args) {
            Ok(status) => status,
            Err(message) => usage(&message),
        },
        "generate" => {
            use kamotsu::generator::{self, Mode};
            let mode = match args {
                [] => Mode::Write,
                [arg] if arg == "--check" => Mode::Check,
                [arg] if arg == "--inputs-digest" => Mode::InputsDigest,
                _ => return usage("generate accepts --check or --inputs-digest"),
            };
            generator::command(&ctx, mode)
        }
        "new" => match args {
            [name] => commands::new::run(&ctx, name),
            _ => usage("`kamotsu new` takes exactly one package name"),
        },
        "plan" | "build" => plan_or_build(&ctx, &command, args, &extras),
        "fetch" | "update" | "bundle" | "registry" => source_command(&ctx, &command, args),
        "why" => match args {
            [flag, step] if flag == "--rebuild" && !step.starts_with('-') => kamotsu::history::why(&ctx, step),
            [name] if !name.starts_with('-') => commands::plan::why(&ctx, name, false),
            [name, flag] if flag == "--all-paths" && !name.starts_with('-') => commands::plan::why(&ctx, name, true),
            [flag, name] if flag == "--all-paths" && !name.starts_with('-') => commands::plan::why(&ctx, name, true),
            _ => usage("`kamotsu why` takes <package> [--all-paths] or --rebuild <step>"),
        },
        "check" => match flags(&["--strict-dependencies"]) {
            Ok(p) if p.is_empty() => commands::check::run(&ctx),
            Ok(p) if p == ["--strict-dependencies"] => commands::check::run_strict_dependencies(&ctx),
            Ok(_) => usage("`kamotsu check` takes only --strict-dependencies"),
            Err(c) => c,
        },
        "prove" => {
            let mut a = commands::prove::Args::default();
            let mut i = 0;
            while i < args.len() {
                let value = args.get(i + 1).cloned();
                match (args[i].as_str(), value) {
                    (flag @ ("--native-proofs" | "--lean-proofs"), _) => {
                        let profile = if flag == "--native-proofs" { Profile::Linear } else { Profile::Lean };
                        if a.profile.replace(profile).is_some() {
                            return usage("select a single proof profile");
                        }
                        i += 1;
                        continue;
                    }
                    ("--search", _) => return usage("`kamotsu prove --search` (running an Omoikane/Naobi provider) is not supported in 0.1"),
                    ("--item", Some(v)) => a.item = Some(v),
                    ("--export", Some(v)) => a.export = Some(PathBuf::from(v)),
                    ("--report", Some(v)) => a.report = Some(PathBuf::from(v)),
                    (other, _) => return usage(&format!("unexpected `{other}` for `kamotsu prove`")),
                }
                i += 2;
            }
            commands::prove::run(&ctx, &a)
        }
        "proof-coverage" => match args {
            [] => kamotsu::native_proof::coverage(&ctx, None),
            [flag, path] if flag == "--report" => kamotsu::native_proof::coverage(&ctx, Some(std::path::Path::new(path))),
            _ => usage("`kamotsu proof-coverage` takes [--report <file>]"),
        },
        "run" => run(&ctx, args),
        "test" if args.iter().any(|a| a == "--bounds") => test_bounds(&ctx, args),
        "test" => test(&ctx, args),
        "fmt" => match flags(&["--check"]) {
            Ok(p) if p.iter().all(|a| a == "--check") => commands::fmt::run(&ctx, !p.is_empty()),
            Ok(_) => usage("`kamotsu fmt` takes only --check"),
            Err(c) => c,
        },
        "lint" => match args {
            [] => commands::lint::run(&ctx),
            [flag] if flag == "--deny-division" => commands::lint::run_with_options(&ctx, true),
            _ => usage("`kamotsu lint` takes only --deny-division"),
        },
        "verify" => {
            let mut positional = Vec::new();
            let mut policy = None;
            let mut expected = None;
            let mut i = 0;
            while i < args.len() {
                if args[i] == "--policy" {
                    match args.get(i + 1) {
                        Some(v) if !v.starts_with("--") && !v.is_empty() && policy.is_none() => policy = Some(PathBuf::from(v)),
                        _ => return usage("supply --policy once with a file"),
                    }
                    i += 2;
                } else if args[i] == "--expect-source-lock" {
                    let Some(value) = args.get(i + 1).and_then(|v| v.parse().ok()) else {
                        return usage("--expect-source-lock requires a sha256 digest");
                    };
                    if expected.replace(value).is_some() {
                        return usage("supply --expect-source-lock once");
                    }
                    i += 2;
                } else if args[i].starts_with("--") {
                    return usage(&format!("unknown option `{}` for `kamotsu verify`", args[i]));
                } else {
                    positional.push(PathBuf::from(&args[i]));
                    i += 1;
                }
            }
            match positional.as_slice() {
                [ofuda, artifact] => kamotsu::verify::verify_expected(&ctx, ofuda, artifact, policy.as_deref(), &Default::default(), expected).exit_code(),
                _ => usage("`kamotsu verify` takes <ofuda> <artifact> [--policy <file>]"),
            }
        }
        "explain" => match args {
            [id] => commands::explain::run(&ctx, id),
            _ => usage("`kamotsu explain` takes one obligation id"),
        },
        "audit" => source_command(&ctx, &command, args),
        "repair" | "add" | "publish" | "doc" => usage(&format!("`kamotsu {command}` is not supported in 0.1")),
        other => usage(&format!("unknown command `{other}`")),
    }
}

#[cfg(test)]
mod cli_tests;

#[cfg(test)]
#[path = "../tests/common/cli_unit.rs"]
mod cli_fixture;
