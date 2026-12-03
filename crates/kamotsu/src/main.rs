//! `kamotsu` binary (kotowari/05-toolchain.md §2).

use kamotsu::commands::{self, Ctx, USAGE};
use kamotsu::report::{Format, Reporter};
use std::path::PathBuf;

const HELP: &str = "\
kamotsu — the Makoto build tool (toolchain 0.1.0, stage S0)

usage: kamotsu [--message-format human|json] [--package <dir>] <command> [options]

commands:
  new <name>                         scaffold a binary package
  check                              check the package and lower it to Core; no proofs
  prove [--item <module::item>] [--export <dir>] [--report <file>]
                                     produce evidence, replay it with Saniwa, update the lock
  build                              checked build (runtime safety checks preserve each fault site)
  build --release [--locked]         prove, replay, build, write the Ofuda and evidence bundle
  run                                execute in the reference interpreter
  test [--native]                    run #[test]s and examples (and natively, with --native)
  fmt [--check]                      format the sources (Misogi)
  lint                               Harae lints
  verify <ofuda> <artifact> [--policy <file>]
                                     independent re-verification of a release
  explain <obligation-id>            an obligation in source terms and in the logic
  audit                              capability use and the assumption ledger (Komainu)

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
        "new" => match args {
            [name] => commands::new::run(&ctx, name),
            _ => usage("`kamotsu new` takes exactly one package name"),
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
        "build" => {
            let p = match flags(&["--release", "--locked"]) {
                Ok(p) => p,
                Err(c) => return c,
            };
            let release = p.iter().any(|a| a == "--release");
            let locked = p.iter().any(|a| a == "--locked");
            if p.iter().any(|a| a != "--release" && a != "--locked") {
                return usage("`kamotsu build` takes only --release and --locked");
            }
            if locked && !release {
                return usage("--locked applies to `kamotsu build --release`");
            }
            if release {
                kamotsu::release::run(&ctx, locked)
            } else {
                commands::build::run(&ctx)
            }
        }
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
            let mut i = 0;
            while i < args.len() {
                if args[i] == "--policy" {
                    match args.get(i + 1) {
                        Some(v) => policy = Some(PathBuf::from(v)),
                        None => return usage("--policy takes a file"),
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
                [ofuda, artifact] => kamotsu::verify::run(&ctx, ofuda, artifact, policy.as_deref()),
                _ => usage("`kamotsu verify` takes <ofuda> <artifact> [--policy <file>]"),
            }
        }
        "explain" => match args {
            [id] => commands::explain::run(&ctx, id),
            _ => usage("`kamotsu explain` takes one obligation id"),
        },
        "audit" => match flags(&[]) {
            Ok(p) if p.is_empty() => commands::audit::run(&ctx),
            Ok(_) => usage("`kamotsu audit` takes no arguments"),
            Err(c) => c,
        },
        "repair" | "add" | "publish" | "doc" => usage(&format!("`kamotsu {command}` is not supported in 0.1")),
        other => usage(&format!("unknown command `{other}`")),
    }
}
