//! `makotoc` binary (kotowari/05-toolchain.md §2): the compiler driver as a component tool, on
//! a package directory.
//!
//! ```text
//! makotoc [--message-format human|json] check        [<package dir>]
//! makotoc [--message-format human|json] emit-core    [--pretty] [<package dir>]
//! makotoc emit-metal --release --item module::name [--device-function] [--library-json] [<package dir>]
//! makotoc [--message-format human|json] emit-c       [--release] [--tune portable|arm64|metal] [--library|--library-json [--kernels] [--inline-rust]|--header] [<package dir>]
//! makotoc [--message-format human|json] obligations  [<package dir>]
//! makotoc [--message-format human|json] run          [<package dir>]
//! ```
//!
//! The package is loaded exactly as `kamotsu` loads it (one snapshot, the front end on its
//! bytes). Both emission modes and the interpreter require the compiler to prove every
//! obligation. `obligations` is a diagnostic command that lists the regenerated goals.
//!
//! Exit status: 0 on success, 1 on a failed check, 2 on a usage error, 3 on inconclusive
//! infrastructure conditions. `run` exits like `kamotsu run`.

use kamotsu::commands::{Ctx, FAILURE, SUCCESS, USAGE};
use kamotsu::report::{Format, Reporter};
use makoto_base::{Diagnostic, Span};
use makoto_cgen::{target::Target as Tune, Mode};
use serde_json::json;
use std::io::Write;
use std::path::PathBuf;
mod metal;

const HELP: &str = "\
makotoc — the Makoto compiler driver (toolchain 0.1.0, stage S0)

usage: makotoc [--classroom] [--message-format human|json] <command> [options] [<package dir>]

  --classroom       add short examples and drawings to common diagnostics

commands:
  check                 check the package and prove its obligations
  emit-core [--pretty]  prove the package and print Core
  emit-metal --release --item module::function [--library-json] [--unroll]
                        emit a Metal map kernel or --device-function
                        standalone maps accept --items-per-thread 1|2|4
                        --profile-generate emits JSON training variants
                        --schedule-arithmetic profiles independent iteration and call schedules
                        --mixed-rotations profiles rotation lowering by shift distance
                        --profile-use FILE recompiles with measured feedback
                        --record-sink ROWSxWORDS adds a fixed uint record writer to a device function
  emit-c [--release] [--library]  print proved C with a binary entry or the public library ABI
  emit-c --header       print a proved library’s public C11 ABI declarations
  emit-c --library-json [--release]  print a JSON object with source and header from one proof replay
  emit-c --release --tune portable|arm64|metal  select instruction scheduling
  emit-c --release --library-json --kernels  include available ARM64 and Metal SHA-256 helpers
  emit-c --release --library-json --inline-rust  include inlinable Rust for eligible scalar and byte functions
  obligations           list every obligation in goal order (Ukehi)
  run                   prove the package and execute it in the reference interpreter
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
    let mut classroom = false;
    let mut flags = Vec::new();
    let mut tune = None;
    let mut item = None;
    let mut factor = None;
    let mut profile = None;
    let mut record_sink = None;
    let mut positional = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--record-sink" => {
                if record_sink.is_some() { return usage("specify --record-sink only once"); }
                record_sink = it.next().filter(|s| !s.starts_with('-'));
                if record_sink.is_none() { return usage("expected ROWSxWORDS after --record-sink"); }
            }
            "--profile-use" => {
                if profile.is_some() { return usage("specify --profile-use only once"); }
                profile = it.next().filter(|v| !v.is_empty() && !v.starts_with('-'));
                if profile.is_none() { return usage("expected profile path after --profile-use"); }
            }
            "--item" => {
                if item.is_some() { return usage("specify --item only once"); }
                item = it.next().filter(|v| !v.is_empty() && !v.starts_with('-'));
                if item.is_none() { return usage("expected module::function after --item"); }
            }
            "--items-per-thread" => {
                if factor.is_some() { return usage("specify --items-per-thread only once"); }
                factor = Some(match it.next().as_deref() {
                    Some("1") => 1, Some("2") => 2, Some("4") => 4,
                    _ => return usage("--items-per-thread takes 1, 2 or 4"),
                });
            }
            "--tune" => {
                if tune.is_some() {
                    return usage("specify --tune only once");
                }
                tune = Some(match it.next().as_deref() {
                    Some("portable") => Tune::Portable,
                    Some("arm64") => Tune::Arm64,
                    Some("metal") => Tune::Metal,
                    _ => return usage("--tune takes portable, arm64 or metal"),
                });
            }
            "--classroom" if !classroom => classroom = true,
            "--classroom" => return usage("supply --classroom once"),
            "--message-format" => match it.next().as_deref() {
                Some("json") => format = Format::Json,
                Some("human") => format = Format::Human,
                _ => return usage("--message-format takes `human` or `json`"),
            },
            "-h" | "--help" | "help" => {
                print!("{HELP}");
                return SUCCESS;
            }
            f if f.starts_with("--") => flags.push(a),
            _ => positional.push(a),
        }
    }
    let Some(command) = positional.first().cloned() else { return usage("no command given") };
    let dir = match positional.len() {
        1 => PathBuf::from("."),
        2 => PathBuf::from(&positional[1]),
        _ => return usage("at most one package directory"),
    };
    let allowed: &[&str] = match command.as_str() {
        "emit-core" => &["--pretty"],
        "emit-metal" => &["--release", "--device-function", "--library-json", "--unroll", "--profile-generate", "--schedule-arithmetic", "--mixed-rotations"],
        "emit-c" => &["--release", "--library", "--header", "--library-json", "--kernels", "--inline-rust"],
        "check" | "obligations" | "run" => &[],
        other => return usage(&format!("unknown command `{other}`")),
    };
    if let Some(f) = flags.iter().find(|f| !allowed.contains(&f.as_str())) {
        return usage(&format!("unknown option `{f}` for `makotoc {command}`"));
    }
    if command != "emit-metal" && record_sink.is_some() {
        return usage("--record-sink applies to emit-metal only");
    }
    if command != "emit-metal" && profile.is_some() {
        return usage("--profile-use applies to emit-metal only");
    }
    if command != "emit-metal" && (item.is_some() || factor.is_some()) {
        return usage("--item and --items-per-thread apply to emit-metal only");
    }
    if tune.is_some() && (command != "emit-c" || !flags.iter().any(|f| f == "--release")) {
        return usage("--tune requires emit-c --release");
    }
    let library_pair = flags.iter().any(|f| f == "--library-json");
    let kernels = flags.iter().any(|f| f == "--kernels");
    let inline_rust = flags.iter().any(|f| f == "--inline-rust");
    if inline_rust && !(library_pair && flags.iter().any(|f| f == "--release")) {
        return usage("--inline-rust requires emit-c --release --library-json");
    }
    if kernels && !(library_pair && flags.iter().any(|f| f == "--release")) {
        return usage("--kernels requires emit-c --release --library-json");
    }
    if library_pair && flags.iter().any(|f| f == "--header" || f == "--library") {
        return usage("--library-json selects both library outputs and takes no other output selector");
    }
    let reporter = Reporter::new(format).with_classroom(classroom);
    let reporter = if command == "run" || command == "emit-metal" || library_pair { reporter.with_json_on_stderr() } else { reporter };
    let root = std::fs::canonicalize(&dir).unwrap_or(dir);
    let ctx = Ctx::new(root, &reporter);
    match command.as_str() {
        "check" => kamotsu::commands::check::run(&ctx),
        "run" => kamotsu::commands::run::run(&ctx),
        "emit-metal" => metal::run(&ctx, &flags, item.as_deref(), factor, profile.as_deref(), record_sink.as_deref()),
        "emit-core" => {
            let Some(pkg) = ctx.load() else { return FAILURE };
            let verified = match kamotsu::compiler::check(&ctx, &pkg) {
                Ok(verified) => verified,
                Err(status) => return status,
            };
            let text = if flags.iter().any(|f| f == "--pretty") {
                makoto_validate::pretty(verified.program())
            } else {
                match verified.program().to_canonical_json() {
                    Ok(t) => t + "\n",
                    Err(e) => {
                        reporter.diagnostic(&Diagnostic::error("K0104", Span::DUMMY, format!("Core is not canonical JSON: {e}")), &pkg.map);
                        return FAILURE;
                    }
                }
            };
            print_out(&text)
        }
        "emit-c" => {
            let Some(pkg) = ctx.load() else { return FAILURE };
            let verified = match kamotsu::compiler::check(&ctx, &pkg) {
                Ok(verified) => verified,
                Err(status) => return status,
            };
            let mode = if flags.iter().any(|f| f == "--release") { Mode::Release } else { Mode::Checked };
            let header = flags.iter().any(|f| f == "--header");
            if header && mode == Mode::Release { return usage("a C header has no execution mode"); }
            let library = flags.iter().any(|f| f == "--library");
            let emission = if kernels || inline_rust {
                kamotsu::native::emit_library_bundle(&verified, mode, tune.unwrap_or(Tune::Portable))
                    .map(|bundle| {
                        let mut result = json!({ "source": bundle.source, "header": bundle.header });
                        if kernels {
                            result["sha256_kernels"] = json!({ "arm64": bundle.arm64, "metal": bundle.metal });
                        }
                        if inline_rust {
                            result["rust_inline"] = json!(bundle.rust_inline);
                        }
                        result.to_string() + "\n"
                    })
            } else if library_pair || (library && tune.is_some()) {
                kamotsu::native::emit_library_pair_tuned(&verified, mode, tune.unwrap_or(Tune::Portable))
                    .map(|(source, header)| if library_pair {
                        json!({ "source": source, "header": header }).to_string() + "\n"
                    } else {
                        source
                    })
            } else if let Some(tune) = tune {
                kamotsu::native::emit_tuned(&verified, mode, makoto_cgen::Target::native(), tune)
            } else if header || library {
                kamotsu::native::emit_library(&verified, mode, header)
            } else {
                kamotsu::native::emit(&verified, mode, makoto_cgen::Target::native())
            };
            match emission {
                Ok(c) => {
                    if library_pair {
                        reporter.status("Makotoc", "C implementation and public C11 header generated from the proved library");
                    } else if header {
                        reporter.status("Makotoc", "public C11 header generated from the proved library");
                    } else {
                        reporter.status("Makotoc", format!("C generated by the trusted back end ({} mode, stage S0)", if mode == Mode::Release { "release" } else { "checked" }));
                    }
                    print_out(&c)
                }
                Err(d) => {
                    reporter.diagnostics(&d, &pkg.map);
                    FAILURE
                }
            }
        }
        "obligations" => {
            let Some(pkg) = ctx.load() else { return FAILURE };
            let g = match kamotsu::prove::generate_goals(&pkg) {
                Ok(g) => g,
                Err(d) => {
                    reporter.diagnostics(&d, &pkg.map);
                    return FAILURE;
                }
            };
            let goals = g.obligations.list.iter().zip(&g.bundle.goal_names);
            let summary = format!("generated {} obligations (definitions {}); ledger: {} entries", g.obligations.len(), g.bundle.definitions_digest, g.obligations.ledger.len());
            // The human status precedes stdout. In JSON it follows the goal records.
            match format {
                Format::Human => {
                    reporter.status("Ukehi", summary);
                    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
                    for (o, goal) in goals {
                        let at = pkg.location(o.span);
                        if writeln!(out, "G{} {} {} {} {}", goal.number, o.id, o.class.as_str(), at.as_deref().unwrap_or("<generated>"), goal.digest).is_err() {
                            return FAILURE;
                        }
                    }
                    if out.flush().is_err() { FAILURE } else { SUCCESS }
                }
                Format::Json => {
                    for (o, goal) in goals {
                        reporter.record(
                            "obligation",
                            json!({ "number": goal.number, "id": o.id, "class": o.class.as_str(), "span": pkg.location(o.span), "goal": goal.digest, "claim": o.description, "depends_on": o.depends_on }),
                        );
                    }
                    reporter.status("Ukehi", summary);
                    SUCCESS
                }
            }
        }
        _ => usage("unknown command"),
    }
}

fn print_out(text: &str) -> i32 {
    let mut out = std::io::stdout();
    if out.write_all(text.as_bytes()).and_then(|_| out.flush()).is_err() {
        return FAILURE;
    }
    SUCCESS
}

#[cfg(test)]
#[path = "../../kamotsu/tests/common/cli_unit.rs"]
mod cli_fixture;

#[cfg(test)]
mod cli_tests;
