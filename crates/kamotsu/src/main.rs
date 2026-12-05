//! `kamotsu` binary (kotowari/05-toolchain.md §2).

use kamotsu::commands::{self, Ctx, USAGE};
use kamotsu::proof_profile::Profile;
use kamotsu::report::{Format, Reporter};
use std::path::{Path, PathBuf};

const HELP: &str = "\
kamotsu — the Makoto build tool (toolchain 0.1.0, stage S0)

usage: kamotsu [--message-format human|json] [--package <dir>] <command> [options]

commands:
  new <name>                         scaffold a binary package
  plan [--release]                   show selected sources, dependencies, and build steps
  why <package> [--all-paths]        trace dependency paths and their declarations
  why --rebuild <step>               explain a step in this root's latest build
  generate [--check | --inputs-digest]
                                     reproduce declared sources, check them, or print the input pin
  fetch [--catalog <sources.toml>] [--root <name>] [--online]
                                     import exact Git pins into a source control directory
  registry digest <index.toml>       print the canonical digest of a local registry snapshot
  registry diff <old> <new>          show additions, changed notices and rewritten registry records
  fetch --index <file> [--root <name>] [--version <range>] [--expect-index <digest>]
                      [--previous-index <old>] [--pin NAME=VERSION]... [--online]
                                     resolve manifest ranges against a reviewed registry snapshot
  update <package> (--catalog <file> | --index <file> [--expect-index <digest>]
                                     [--previous-index <old>] [--pin NAME=VERSION]...)
                   (--preview | --apply <proposal-digest>) [--online]
                                     review or apply a change to a selected pin
  bundle export <new-dir>            export the complete pinned source closure
  bundle verify <dir> [--expect-source-lock <digest>]
                                     rehash a portable bundle and regenerate its linked Core
  check                              check the package and prove its obligations
  prove [--native-proofs|--lean-proofs] [--item <module::item>] [--export <dir>] [--report <file>]
                                     produce evidence, replay it with Saniwa, update the lock
  build                              prove and build with runtime safety checks retained
  proof-coverage [--report <file>]   measure native proof replay without updating the lock
  build --release [--locked] [--native-proofs|--lean-proofs]
                                     publish the immutable generation and show its path and target/release
  run                                prove and execute in the reference interpreter
  test [--native]                    prove, then run #[test]s and examples (also natively with --native)
  fmt [--check]                      format the sources (Misogi)
  lint                               Harae lints
  verify <ofuda> <artifact> [--policy <file>] [--expect-source-lock <digest>]
                                     independent re-verification of a release
  explain <obligation-id>            an obligation in source terms and in the logic
  audit                              capability use and the assumption ledger (Komainu)
  audit --index <file> [--expect-index <digest>]
                                     also check locked releases for yanks and advisories

build and plan accept --workspace [--member <path>]... to select roots from
Kamotsu.workspace.toml. Both accept --locked and proof profile flags with --release.
Rebuild steps: check, goals, search, replay, native, policy, publish.

Release publication reuses identical generations, refuses divergent ones, and keeps
the preceding generation when switching target/release.
Registry path declarations need a held version, a range from the root, or an exact
operator pin. The root has its own version request. With an existing lock, --previous-index
checks the full history. Otherwise fetch and update check only the locked records.
Missing sources require acquisition, and authentication failures stop resolution.
Fetch and update report candidates bypassed after verification. Preview labels downgrades.

exit status: 0 success; 1 refused or failed; 2 usage; 3 infrastructure unavailable or
inconclusive; 4 (verify) source-proof replay passed, native checks pending.
";

fn main() {
    std::process::exit(real_main(std::env::args().skip(1).collect()));
}

fn usage(msg: &str) -> i32 {
    eprintln!("error[K0001]: {msg}\n\n{HELP}");
    USAGE
}

fn plan_or_build(ctx: &Ctx, command: &str, args: &[String]) -> i32 {
    let mut release = false;
    let mut locked = false;
    let mut profile = None;
    let mut workspace = false;
    let mut members = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--release" => release = true,
            "--locked" => locked = true,
            "--workspace" => workspace = true,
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
        "plan" => commands::plan::run_with_profile(root, release, locked, profile),
        _ if release => kamotsu::release::run_with_profile(root, locked, profile),
        _ => commands::build::run(root),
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
    let mut package = None;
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
            name if command == "update" && !name.starts_with('-') && package.is_none() => package = Some(name),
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
        match (package, source, preview, apply) {
            (Some(name), Some(source), true, None) => commands::update_from(ctx, name, source, None, online),
            (Some(name), Some(source), false, Some(digest)) => commands::update_from(ctx, name, source, Some(digest), online),
            _ => usage("update takes a package, a catalog or index, and exactly one of --preview or --apply <digest>"),
        }
    }
}

fn real_main(args: Vec<String>) -> i32 {
    let mut format = Format::Human;
    let mut package = PathBuf::from(".");
    let mut rest: Vec<String> = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--message-format" => match it.next().as_deref() {
                Some("json") => format = Format::Json,
                Some("human") => format = Format::Human,
                _ => return usage("--message-format takes `human` or `json`"),
            },
            "--package" => match it.next() {
                Some(p) => package = PathBuf::from(p),
                None => return usage("--package takes a directory"),
            },
            "-h" | "--help" | "help" => {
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
    let args = &rest[1..];
    let reporter = if command == "run" { Reporter::new(format).with_json_on_stderr() } else { Reporter::new(format) };
    let root = std::fs::canonicalize(&package).unwrap_or(package);
    let ctx = Ctx { root, reporter: &reporter };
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
        "plan" | "build" => plan_or_build(&ctx, &command, args),
        "fetch" | "update" | "bundle" | "registry" => source_command(&ctx, &command, args),
        "why" => match args {
            [flag, step] if flag == "--rebuild" && !step.starts_with('-') => kamotsu::history::why(&ctx, step),
            [name] if !name.starts_with('-') => commands::plan::why(&ctx, name, false),
            [name, flag] if flag == "--all-paths" && !name.starts_with('-') => commands::plan::why(&ctx, name, true),
            [flag, name] if flag == "--all-paths" && !name.starts_with('-') => commands::plan::why(&ctx, name, true),
            _ => usage("`kamotsu why` takes <package> [--all-paths] or --rebuild <step>"),
        },
        "check" => match flags(&[]) {
            Ok(p) if p.is_empty() => commands::check::run(&ctx),
            Ok(_) => usage("`kamotsu check` takes no arguments"),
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
        "run" => match flags(&[]) {
            Ok(p) if p.is_empty() => commands::run::run(&ctx),
            Ok(_) => usage("`kamotsu run` takes no arguments"),
            Err(c) => c,
        },
        "test" => match flags(&["--native"]) {
            Ok(p) if p.iter().all(|a| a == "--native") => commands::test::run(&ctx, !p.is_empty()),
            Ok(_) => usage("`kamotsu test` takes only --native"),
            Err(c) => c,
        },
        "fmt" => match flags(&["--check"]) {
            Ok(p) if p.iter().all(|a| a == "--check") => commands::fmt::run(&ctx, !p.is_empty()),
            Ok(_) => usage("`kamotsu fmt` takes only --check"),
            Err(c) => c,
        },
        "lint" => match flags(&[]) {
            Ok(p) if p.is_empty() => commands::lint::run(&ctx),
            Ok(_) => usage("`kamotsu lint` takes no arguments"),
            Err(c) => c,
        },
        "verify" => {
            let mut positional = Vec::new();
            let mut policy = None;
            let mut expected = None;
            let mut i = 0;
            while i < args.len() {
                if args[i] == "--policy" {
                    match args.get(i + 1) {
                        Some(v) => policy = Some(PathBuf::from(v)),
                        None => return usage("--policy takes a file"),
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
