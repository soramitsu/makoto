//! The order fixture of `kotowari/06-bootstrap.md` §5 item 3: on a one-element array,
//! `a[1] = { print_bool(true); 0u8 };` produces an open `bounds` obligation before the
//! right-hand side's statements in Core. The compiler refuses execution, and the interpreter
//! and checked native component agree on fault identity and evaluation order.

mod common;

use common::*;
use makoto_core::{Callee, StmtKind};

const MAIN: &str = "fn main()\n    uses io\n{\n    let mut a: [u8; 1] = [0u8; 1];\n    a[1] = {\n        print_bool(true);\n        0u8\n    };\n}\n";

fn package(d: &Dir) {
    std::fs::create_dir_all(d.path().join("src")).unwrap();
    std::fs::write(d.path().join("Kamotsu.toml"), kamotsu::commands::new::manifest("order")).unwrap();
    std::fs::write(d.path().join("src/main.mkt"), MAIN).unwrap();
}

#[test]
fn the_bounds_check_precedes_the_right_hand_side_everywhere() {
    let d = Dir::new("order");
    package(&d);

    // Core: the BoundsCheck's site precedes the call of print_bool.
    let pkg = kamotsu::load(d.path()).unwrap_or_else(|e| panic!("{:?}", e.diagnostics.iter().map(|x| &x.message).collect::<Vec<_>>()));
    let p = pkg.program();
    let main = p.func(p.entry.unwrap());
    let mut bounds = None;
    let mut call = None;
    for s in main.body.as_ref().unwrap() {
        match &s.kind {
            StmtKind::BoundsCheck { .. } => bounds = bounds.or(Some(s.site)),
            StmtKind::Call { callee: Callee::Fn(f), .. } if p.func(*f).intrinsic.is_some() => call = call.or(Some(s.site)),
            _ => {}
        }
    }
    let (bounds, call) = (bounds.expect("a BoundsCheck"), call.expect("the print_bool call"));
    assert!(bounds < call, "the bounds check (s{}) must precede the right-hand side (s{})", bounds.0, call.0);
    let id = format!("main::main#s{}.bounds.1", bounds.0);
    let g = kamotsu::prove::generate(&pkg).unwrap();
    let pos = |pred: &dyn Fn(&str) -> bool| g.obligations.list.iter().position(|o| pred(&o.id));
    assert!(pos(&|x| x == id).is_some(), "obligation {id} is generated");

    for args in [&["check"][..], &["run"], &["build"], &["test"], &["build", "--release", "--native-proofs"]] {
        let run = kamotsu(d.path(), args);
        assert_eq!(run.code, 1, "{args:?}: {}", run.summary());
        assert!(run.messages_of("K0201").iter().any(|m| m.contains(&id)), "{args:?}: {}", run.summary());
        if args == ["run"] {
            assert!(run.stdout.is_empty());
        }
    }
    assert!(!d.path().join("target/debug/order").exists());
    assert!(!d.path().join("target/release").exists());

    let mut output = Vec::new();
    let run = makoto_interp::Interpreter::new(p).unwrap().run_entry(&mut output).unwrap();
    let makoto_interp::Outcome::Fault(fault) = run.run.outcome else {
        panic!("expected a bounds fault: {run:?}");
    };
    assert!(output.is_empty());
    assert_eq!(fault.id(), id);

    require_tools!();
    let out = std::process::Command::new(build_checked_component(d.path(), false)).output().unwrap();
    assert_eq!(out.status.code(), Some(101));
    assert!(out.stdout.is_empty());
    assert_eq!(String::from_utf8_lossy(&out.stderr).split_whitespace().next(), Some(id.as_str()));
}
