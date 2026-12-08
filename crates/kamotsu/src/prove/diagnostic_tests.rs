//! Map admission diagnostics from the generated module back to source. A generated
//! location is sufficient to test this translation without an installed Lean worker.
use super::*;
use crate::native::WorkDir;

#[test]
fn admission_notes_track_recursive_definitions_and_do_not_guess_between_goals() {
    let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = tmp.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        crate::commands::new::manifest("count"),
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.mkt"),
        r#"
spec fn count(n: int) -> int
    requires n >= 0
    decreases n
{ if n == 0 { 0 } else { 1 + count(n - 1) } }
fn main() {
    assert count(0) == 0;
    assert count(1) == 1;
}
"#,
    )
    .unwrap();
    let package = crate::load(root).unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = generate_goals(&package).unwrap();
    let line =
        |text: &str, prefix: &str| text.lines().position(|l| l.starts_with(prefix)).unwrap() + 1;
    let n = line(&generated.bundle.defs, "def m_main.sf_count");
    let note = format!("MakotoPkg/Defs.lean:{n}:1: makoto_decreasing failed");
    let rejected = Diagnostic::error("W0003", Span::DUMMY, "MakotoPkg.Defs rejected")
        .with_note(note.clone())
        .with_note(note.clone());
    let mapped = explain_rejected_module(&generated, rejected);
    assert_eq!(mapped.span, generated.spec_fns[0].span);
    assert!(mapped.notes[0].contains("main::count"));
    let termination = generated
        .obligations
        .list
        .iter()
        .find(|o| o.class.as_str() == "termination")
        .unwrap();
    assert!(mapped.notes[0].contains(&termination.id));
    assert_eq!(&mapped.notes[1..], &[note.clone(), note]);

    let notes = |i| {
        format!(
            "MakotoPkg/Goals.lean:{}:3: rejected",
            line(&generated.bundle.goals, &format!("def G{i} :"))
        )
    };
    let first =
        Diagnostic::error("W0003", Span::DUMMY, "MakotoPkg.Goals rejected").with_note(notes(1));
    let mapped = explain_rejected_module(&generated, first.clone());
    assert_eq!(mapped.span, generated.obligations.list[0].span);
    assert!(mapped.notes[0].contains(&generated.obligations.list[0].id));
    let last = generated.obligations.list.len();
    let mixed = first.with_note(notes(last)).with_note("unrelated location");
    let mapped = explain_rejected_module(&generated, mixed);
    assert_eq!(mapped.span, Span::DUMMY);
    assert!(mapped.notes[1].contains(&generated.obligations.list[last - 1].id));
    assert_eq!(mapped.notes.last().unwrap(), "unrelated location");
}
