//! Ill-formed Core must fail before a release translation unit is available.
use makoto_cgen::{emit_c, Mode};
use makoto_core::*;
use makoto_validate::build::*;

fn package(f: Func) -> Program {
    let mut p = ProgramBuilder::new("refusals");
    let entry = p.add_fn(f);
    p.set_entry(entry);
    p.finish()
}

fn expect_refusal(p: &Program) {
    assert!(makoto_validate::validate(p).is_err());
    for mode in [Mode::Checked, Mode::Release] {
        let errors = emit_c(p, mode).expect_err("ill-formed Core was emitted");
        assert!(errors.has_errors());
    }
}

#[test]
fn a_plain_usize_is_not_a_checked_index() {
    let byte = Ty::Int(IntTy::U8);
    let mut f = FnBuilder::new("main", "main", byte.clone());
    let array = f.local("a", Ty::Array(Box::new(byte.clone()), 1));
    let index = f.temp(Ty::Int(IntTy::Usize));
    let result = f.temp(byte);
    let p = package(f.finish(vec![
        let_(array, Rvalue::Array(vec![cint(1, IntTy::U8)])),
        let_(index, use_(cint(99, IntTy::Usize))),
        let_(result, Rvalue::Load(pl_index(pl(array), index))),
        ret(copy(result)),
    ]));
    expect_refusal(&p);
}

#[test]
fn checked_index_cannot_be_reused_with_a_different_root() {
    let byte = Ty::Int(IntTy::U8);
    let mut f = FnBuilder::new("main", "main", byte.clone());
    let a = f.local("a", Ty::Array(Box::new(byte.clone()), 2));
    let b = f.local("b", Ty::Array(Box::new(byte.clone()), 1));
    let index = f.temp(Ty::Int(IntTy::Usize));
    let result = f.temp(byte);
    let p = package(f.finish(vec![
        let_(
            a,
            Rvalue::Repeat {
                elem: cint(0, IntTy::U8),
                len: 2,
            },
        ),
        let_(b, Rvalue::Array(vec![cint(0, IntTy::U8)])),
        bounds_check(index, cint(1, IntTy::Usize), pl(a)),
        let_(result, Rvalue::Load(pl_index(pl(b), index))),
        ret(copy(result)),
    ]));
    expect_refusal(&p);
}

#[test]
fn binary_entry_and_supported_storage() {
    let base = package(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    makoto_validate::validate(&base).expect("well-formed starting program");
    let mut no_entry = base.clone();
    no_entry.entry = None;
    expect_refusal(&no_entry);
    expect_unsupported(&no_entry);
    let mut wrong_main = base;
    let entry = wrong_main.entry.unwrap();
    wrong_main.fns[entry.index()].name = QName::new("aux", "main");
    expect_refusal(&wrong_main);

    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.local("too_big", Ty::Array(Box::new(Ty::Int(IntTy::U8)), 65536));
    let oversized = package(f.finish(vec![ret_unit()]));
    expect_refusal(&oversized);
    expect_unsupported(&oversized);
}

fn expect_unsupported(p: &Program) {
    let errors = emit_c(p, Mode::Release).unwrap_err();
    assert!(errors
        .iter()
        .any(|d| d.message.contains("not supported in 0.1")
            || d.notes
                .iter()
                .any(|note| note.contains("not supported in 0.1"))));
}

#[test]
fn saved_subscript_reports_one_fault_site_for_multiple_accesses() {
    let byte = Ty::Int(IntTy::U8);
    let mut f = FnBuilder::new("main", "main", byte.clone());
    let array = f.local_mut("a", Ty::Array(Box::new(byte.clone()), 1));
    let cursor = f.local_mut("cursor", Ty::Int(IntTy::Usize));
    let index = f.temp(Ty::Int(IntTy::Usize));
    let first = f.temp(byte.clone());
    let second = f.temp(byte);
    let element = pl_index(pl(array), index);
    let p = package(f.finish(vec![
        let_(array, Rvalue::Array(vec![cint(7, IntTy::U8)])),
        let_(cursor, use_(cint(0, IntTy::Usize))),
        bounds_check(index, copy(cursor), pl(array)),
        let_(first, Rvalue::Load(element.clone())),
        assign(element.clone(), copy(first)),
        let_(second, Rvalue::Load(element)),
        ret(copy(second)),
    ]));
    makoto_validate::validate(&p).unwrap();
    let checked = emit_c(&p, Mode::Checked).unwrap();
    assert_eq!(checked.matches(", stderr);").count(), 1);
    assert_eq!(checked.matches("mk_checked_fault(\"").count(), 1);
    let release = emit_c(&p, Mode::Release).unwrap();
    assert!(!release.contains(", stderr);"));
    assert!(!release.contains("exit("));
}
