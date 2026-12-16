use super::*;
use crate::{samples, validate};

#[test]
fn diagnostics_and_full_listings_distinguish_checked_and_wrapping_operations() {
    use BinOp::*;
    for (operator, spelling) in [
        (Add, "+"),
        (AddWrap, "+%"),
        (Sub, "-"),
        (SubWrap, "-%"),
        (Mul, "*"),
        (MulWrap, "*%"),
        (Div, "/"),
        (Rem, "%"),
        (Shl, "<<"),
        (ShlWrap, "<<%"),
        (Shr, ">>"),
        (BitAnd, "&"),
        (BitOr, "|"),
        (BitXor, "^"),
        (Lt, "<"),
        (Le, "<="),
        (Gt, ">"),
        (Ge, ">="),
        (Eq, "=="),
        (Ne, "!="),
    ] {
        let (program, id) = samples::binary_op(operator, IntTy::I32);
        validate(&program).unwrap();
        let f = &program.fns[id.index()];
        let detail = pretty_stmt(&program, &f.locals, &f.body.as_ref().unwrap()[0]);
        let expected = format!("s0: let %t0#2 = a#0 {spelling} b#1");
        assert_eq!(detail, expected);
        assert!(pretty(&program).lines().any(|s| s.trim() == expected));
    }
    for (wrapping, spelling) in [(false, "as"), (true, "as%")] {
        let (program, _) = samples::cast_op(IntTy::I32, IntTy::U8, wrapping);
        assert!(pretty(&program).contains(&format!("s0: let %t0#1 = a#0 {spelling} u8")));
    }
}

#[test]
fn aggregate_listing_preserves_copy_moves_borrow_paths_and_non_utf8_bytes() {
    let text = pretty(&samples::aggregates());
    for part in [
        "move b#",
        "s20: call main::fill(&mut b2#11.data, %t7#12)",
        "main::Color::Green",
        "Some(",
        "None",
        "\\x00\\xff",
    ] {
        assert!(text.contains(part), "missing {part:?} in {text}");
    }
    assert!(!text.contains('\0'));
    assert!(!text.contains('\u{fffd}'));
}

#[test]
fn mutable_example_transitions_and_forbidden_results_are_distinguishable() {
    let text = pretty(&samples::transfer());
    let rows: Vec<_> = text
        .lines()
        .filter(|s| s.trim().starts_with("example "))
        .collect();
    assert!(
        rows.iter()
            .any(|s| s.contains("=>") && s.contains(" == true")),
        "{rows:?}"
    );
    assert!(
        rows.iter().any(|s| s.contains("=>") && s.contains(" != ")),
        "{rows:?}"
    );
    assert!(text.contains("old("), "{text}");
}

#[test]
fn diagnostic_summaries_name_the_branch_or_loop_without_inlining_its_children() {
    for program in [
        samples::binary_search(),
        samples::aggregates(),
        samples::factorial(),
    ] {
        let listing = pretty(&program);
        let mut controls = 0;
        for function in &program.fns {
            for statement in function.body.iter().flatten() {
                let prefix = match statement.kind {
                    StmtKind::If { .. } => "if ",
                    StmtKind::Switch { .. } => "switch ",
                    StmtKind::While { .. } => "while ",
                    StmtKind::Let { .. }
                    | StmtKind::BoundsCheck { .. }
                    | StmtKind::Assign { .. }
                    | StmtKind::Call { .. }
                    | StmtKind::Return { .. }
                    | StmtKind::Unreachable
                    | StmtKind::Break { .. }
                    | StmtKind::Continue { .. }
                    | StmtKind::VariantCheck { .. }
                    | StmtKind::RangeCheck { .. }
                    | StmtKind::Drop { .. }
                    | StmtKind::Spawn { .. }
                    | StmtKind::WithLock { .. }
                    | StmtKind::Ghost(_) => continue,
                };
                let row = pretty_stmt(&program, &function.locals, statement);
                assert!(
                    row.starts_with(&format!("s{}: {prefix}", statement.site.0)),
                    "{row}"
                );
                assert!(row.contains("{ … }") && !row.contains('\n'));
                assert!(!listing.contains(&row));
                controls += 1;
            }
        }
        assert!(controls > 0);
    }
}
