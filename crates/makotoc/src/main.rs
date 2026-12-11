//! `makotoc` binary (kotowari/05-toolchain.md §2): the compiler driver as a component tool, on
//! a package directory.
//!
//! ```text
//! makotoc [--message-format human|json] check        [<package dir>]
//! makotoc [--message-format human|json] emit-core    [--pretty] [<package dir>]
//! makotoc [--message-format human|json] emit-c       [--release] [--library|--library-json|--header] [<package dir>]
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
//!
//! [0.2] `emit-c --library`, `--header` and `--library-json` export only what a C caller can
//! use (ch. 05 §11.3, §11.9): an exported function that is a generic instance or impl method,
//! is partial, has an effect other than `io` and `alloc`, or has a heap-typed parameter is
//! refused with `C0722` ([`export_refusals`]), one diagnostic per reason, before any C is
//! generated. A 0.1 library has none of these, so its output is unchanged.

use kamotsu::commands::{Ctx, FAILURE, SUCCESS, USAGE};
use kamotsu::report::{Format, Reporter};
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_cgen::Mode;
use makoto_core::{Effect, Func, Program, Ty, TypeDef};
use std::collections::BTreeSet;
use serde_json::json;
use std::io::Write;
use std::path::PathBuf;

const HELP: &str = "\
makotoc — the Makoto compiler driver (toolchain 0.1.0, stage S0)

usage: makotoc [--message-format human|json] <command> [options] [<package dir>]

commands:
  check                 check the package and prove its obligations
  emit-core [--pretty]  prove the package and print Core
  emit-c [--release] [--library]  print proved C with a binary entry or the public library ABI
  emit-c --header       print a proved library’s public C11 ABI declarations
  emit-c --library-json [--release]  print a JSON object with source and header from one proof replay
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
    let mut flags = Vec::new();
    let mut positional = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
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
        "emit-c" => &["--release", "--library", "--header", "--library-json"],
        "check" | "obligations" | "run" => &[],
        other => return usage(&format!("unknown command `{other}`")),
    };
    if let Some(f) = flags.iter().find(|f| !allowed.contains(&f.as_str())) {
        return usage(&format!("unknown option `{f}` for `makotoc {command}`"));
    }
    let library_pair = flags.iter().any(|f| f == "--library-json");
    if library_pair && flags.iter().any(|f| f == "--header" || f == "--library") {
        return usage("--library-json selects both library outputs and takes no other output selector");
    }
    let reporter = if command == "run" || library_pair { Reporter::new(format).with_json_on_stderr() } else { Reporter::new(format) };
    let root = std::fs::canonicalize(&dir).unwrap_or(dir);
    let ctx = Ctx::new(root, &reporter);
    match command.as_str() {
        "check" => kamotsu::commands::check::run(&ctx),
        "run" => kamotsu::commands::run::run(&ctx),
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
            if library_pair || header || flags.iter().any(|f| f == "--library") {
                if let Some(modules) = &pkg.manifest.library {
                    let refused = export_refusals(verified.program(), modules);
                    if refused.has_errors() {
                        reporter.diagnostics(&refused, &pkg.map);
                        return FAILURE;
                    }
                }
            }
            let emission = if library_pair {
                kamotsu::native::emit_library_pair(&verified, mode)
                    .map(|(source, header)| json!({ "source": source, "header": header }).to_string() + "\n")
            } else if header || flags.iter().any(|f| f == "--library") {
                kamotsu::native::emit_library(&verified, mode, header)
            } else {
                kamotsu::native::emit(&verified, mode)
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
            let mut text = String::new();
            for (o, goal) in g.obligations.list.iter().zip(&g.bundle.goal_names) {
                let at = pkg.location(o.span).unwrap_or_else(|| "<generated>".into());
                text.push_str(&format!("G{} {} {} {} {}\n", goal.number, o.id, o.class.as_str(), at, goal.digest));
                reporter.record(
                    "obligation",
                    json!({ "number": goal.number, "id": o.id, "class": o.class.as_str(), "span": pkg.location(o.span), "goal": goal.digest.to_string(), "claim": o.description, "depends_on": o.depends_on }),
                );
            }
            reporter.status("Ukehi", format!("generated {} obligations (definitions {}); ledger: {} entries", g.obligations.len(), g.bundle.definitions_digest, g.obligations.ledger.len()));
            if format == Format::Human {
                print_out(&text)
            } else {
                SUCCESS
            }
        }
        _ => usage("unknown command"),
    }
}

/// [0.2] `C0722`: the reasons the public C interface of a library cannot include each exported
/// function (a public, non-test, non-intrinsic function of a `[library] modules` module, as
/// the back end selects them).
fn export_refusals(program: &Program, modules: &BTreeSet<String>) -> Diagnostics {
    let mut out = Diagnostics::new();
    for f in program.fns.iter().filter(|f| f.public && !f.test && f.intrinsic.is_none() && modules.contains(&f.name.module)) {
        let mut refuse = |why: String| {
            out.push(Diagnostic::error(makoto_cgen::C_REFUSED_EXPORT, f.span, format!("`{}` cannot be exported to C: {why}", f.name)));
        };
        if f.name.name.contains('<') {
            refuse("it is an instance of a generic function or an impl method; export a monomorphic wrapper".into());
        }
        if f.partial {
            refuse("it is a partial function (termination is not proved)".into());
        }
        let others: Vec<&str> = f.effects.iter().filter(|e| !matches!(e, Effect::Io | Effect::Alloc)).map(|e| e.name()).collect();
        if !others.is_empty() {
            refuse(format!("it has the effect(s) {}; an exported function may use only `io` and `alloc`", others.join(", ")));
        }
        if let Some(param) = heap_param(program, f) {
            refuse(format!("parameter `{param}` has a heap type, which the C interface cannot own"));
        }
    }
    out
}

/// The name of the first parameter of `f` whose type holds a 0.2 resource (`Box`, `Vec`,
/// `Shared`, `Mutex`, `Atomic`, `Task`), directly or through a struct, enum or refinement.
fn heap_param(program: &Program, f: &Func) -> Option<String> {
    fn heap(program: &Program, ty: &Ty, seen: &mut BTreeSet<u32>) -> bool {
        match ty {
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => true,
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Option(t) => heap(program, t, seen),
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => {
                if !seen.insert(id.0) {
                    return false;
                }
                match program.ty(*id) {
                    TypeDef::Struct(s) => s.fields.iter().any(|field| heap(program, &field.ty, seen)),
                    TypeDef::Enum(e) => e.payloads.iter().flatten().any(|t| heap(program, t, seen)),
                    TypeDef::Refine(r) => heap(program, &r.base, seen),
                }
            }
            _ => false,
        }
    }
    f.params.iter().find_map(|p| {
        let local = &f.locals[p.local.index()];
        let name = match &local.origin {
            makoto_core::LocalOrigin::Source { name, .. } => name.clone(),
            makoto_core::LocalOrigin::Temp(n) => format!("_{n}"),
        };
        heap(program, &local.ty, &mut BTreeSet::new()).then_some(name)
    })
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

#[cfg(test)]
mod export_tests {
    use super::*;

    fn library() -> Program {
        let files: Vec<(&str, &[u8])> = vec![
            ("src/main.mkt", b"mod m;\n\nfn main() {\n}\n"),
            ("src/m.mkt", b"pub fn add(a: u8, b: u8) -> u16 {\n    (a as u16) + (b as u16)\n}\n\nfn private_helper() {\n}\n"),
        ];
        makoto_front::check_package(&files, &makoto_front::Options { package: "p".into(), granted: None })
            .unwrap_or_else(|d| panic!("{:?}", d.iter().map(|x| x.message.clone()).collect::<Vec<_>>()))
            .program
    }

    fn codes(p: &Program) -> Vec<String> {
        export_refusals(p, &BTreeSet::from(["m".to_string()])).iter().map(|d| d.message.clone()).collect()
    }

    #[test]
    fn a_01_library_exports_unchanged() {
        assert_eq!(codes(&library()), Vec::<String>::new());
    }

    #[test]
    fn each_02_export_restriction_is_c0722() {
        let base = library();
        let add = base.fns.iter().position(|f| f.name.name == "add").unwrap();
        let refused = |edit: &dyn Fn(&mut Func)| {
            let mut p = base.clone();
            edit(&mut p.fns[add]);
            let d = export_refusals(&p, &BTreeSet::from(["m".to_string()]));
            assert!(d.iter().all(|d| d.code == makoto_cgen::C_REFUSED_EXPORT));
            d.iter().map(|d| d.message.clone()).collect::<Vec<_>>()
        };
        assert!(refused(&|f| f.partial = true)[0].contains("partial"));
        assert!(refused(&|f| f.name.name = "add<u8>".into())[0].contains("generic"));
        assert!(refused(&|f| f.effects = vec![Effect::Io, Effect::Net])[0].contains("net"));
        assert!(refused(&|f| f.effects = vec![Effect::Io, Effect::Alloc]).is_empty());
        let heap = refused(&|f| {
            let local = f.params[0].local.index();
            f.locals[local].ty = Ty::Vec(Box::new(Ty::Int(makoto_core::IntTy::U8)));
        });
        assert_eq!(heap.len(), 1);
        assert!(heap[0].contains("parameter `a`"), "{heap:?}");
        // Several reasons: one diagnostic each.
        assert_eq!(refused(&|f| { f.partial = true; f.effects = vec![Effect::Thread]; }).len(), 2);
        // Functions outside the exported modules are not checked.
        let mut p = base.clone();
        p.fns[add].partial = true;
        assert!(export_refusals(&p, &BTreeSet::new()).is_empty());
    }
}
