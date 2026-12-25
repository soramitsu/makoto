use super::{function, implementation, program};
use crate::{Mode, emit_c, emit_library, emit_library_pair, emit_test_suite};
use makoto_core::{FnId, Intrinsic};
use std::collections::BTreeSet;

#[test]
fn generated_harness_selects_the_requested_case_ids_and_refuses_invalid_core_requests() {
    let p = program(
        r#"
        fn with_argument(a: u8) -> u8 { a }
        fn ordinary_first() {}
        fn ordinary_second() {}
        fn main() {}
    "#,
    );
    let first = function(&p, "ordinary_first");
    let second = function(&p, "ordinary_second");
    let c = emit_test_suite(&p, &[second, first]).unwrap();
    let selection = c.split_once("int main(int argc, char **argv) {").unwrap().1;
    assert!(selection.contains("if (argc != 2 || !argv[1][0]) return 2;"));
    assert!(selection.contains("if (*p < '0' || *p > '9') return 2;"));
    assert!(selection.contains("if (selected > (SIZE_MAX - digit) / 10) return 2;"));
    assert!(selection.contains(&format!("case 0: (void)mk_fn{}(); return 0;", second.0)));
    assert!(selection.contains(&format!("case 1: (void)mk_fn{}(); return 0;", first.0)));
    assert!(selection.contains("default: return 2;"));
    for cases in [
        vec![],
        vec![first, FnId(u32::MAX)],
        vec![function(&p, "with_argument")],
        vec![makoto_validate::build::intrinsic_id(Intrinsic::Println)],
    ] {
        let refused = emit_test_suite(&p, &cases).unwrap_err();
        assert!(
            refused
                .iter()
                .any(|d| d.code == "C0101" && d.message.contains("unit test harnesses"))
        );
    }
}

#[test]
fn public_library_exports_preserve_loan_modes_and_namespace_the_aggregate_types() {
    let p = program(
        r#"
        pub struct Byte { pub value: u8 }
        pub fn replace(out: &mut Byte, input: &Byte, ghost pre: bool) {
            out.value = input.value;
        }
        fn private_byte(n: u8) -> Byte { Byte { value: n } }
        pub fn make(n: u8) -> Byte { private_byte(n) }
        fn main() {}
    "#,
    );
    let modules = BTreeSet::from(["main".into()]);
    let (c, header) = emit_library_pair(&p, Mode::Checked, &modules).unwrap();
    assert_eq!(c, emit_library(&p, Mode::Checked, &modules, false).unwrap());
    assert_eq!(
        header,
        emit_library(&p, Mode::Checked, &modules, true).unwrap()
    );
    assert!(!c.contains("int main("));
    assert!(!header.contains("private_byte"));
    assert!(!header.contains("mk_fn"));
    let prefix = "makoto_x10_6367656e2d7465737473_";
    let replace = format!("{prefix}4main_replace");
    let decl = format!("{prefix}unit {replace}({prefix}s0 *v0, const {prefix}s0 *v1);");
    assert!(header.contains(&decl), "{header}");
    assert!(header.contains(&format!("{prefix}s0 {prefix}4main_make(uint8_t v0);")));
    assert!(c.contains(&format!("mk_unit {replace}(mk_s0 *v0, const mk_s0 *v1)")));
    assert!(c.contains(&format!(
        "return mk_fn{}(v0, (mk_s0 *)v1);",
        function(&p, "replace").0
    )));

    let (other, other_header) =
        emit_library_pair(&p, Mode::Checked, &BTreeSet::from(["hidden".into()])).unwrap();
    assert!(!other.contains(&replace) && !other_header.contains(&replace));
    assert!(other.contains(&format!("(void)&mk_fn{};", function(&p, "make").0)));
}

#[test]
fn a_library_exports_methods_under_c_identifiers() {
    let source = br#"
        pub enum Side { Left, Right }
        impl Side {
            pub fn code(&self) -> u8 { match self { Side::Left => 7u8, Side::Right => 9u8 } }
        }
        pub fn code(n: u8) -> u8 { n }
        pub fn Side_code(n: u8) -> u8 { n }
        fn main() {}
    "#;
    let options = makoto_front::Options { package: "cgen-tests".into(), granted: None };
    let p = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2, &[("src/main.mkt", source)], &options, &[],
    ).unwrap_or_else(|e| panic!("{e:?}")).program;
    let modules = BTreeSet::from(["main".into()]);
    let prefix = "makoto_x10_6367656e2d7465737473_4main_";
    for mode in [Mode::Checked, Mode::Release] {
        let (c, header) = emit_library_pair(&p, mode, &modules).unwrap();
        for name in ["4main4Side_code", "code", "Side_code"] {
            let symbol = format!(" {prefix}{name}(");
            assert_eq!((c.matches(&symbol).count(), header.matches(&symbol).count()), (1, 1), "{name}\n{header}");
        }
        assert!(!c.contains("::") && !header.contains("::"));
        let host = format!("{c}\nint main(void) {{ mk_e0 right = {{ .tag = 1 }}; return {prefix}4main4Side_code(&right) != 9; }}\n");
        let run = super::core02::native(&host, &[], true);
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    }
}

#[test]
fn wide_literals_read_byte_and_signed_print_emit_only_the_needed_support() {
    let p = program(
        r#"
        fn main() -> u8 uses io {
            print_bool(true);
            print_str("\\0");
            print_int(i64::MIN);
            println();
            print_uint(u64::MAX);
            print_str("!");
            match read_byte() { Some(byte) => byte, None => 0 }
        }
    "#,
    );
    let checked = emit_c(&p, Mode::Checked).unwrap();
    let main = implementation(&checked, &p, "main");
    for fragment in [
        "int byte = MK_STDIN_BYTE();",
        "EOF",
        "UINT64_C(9223372036854775808)",
        "UINT64_C(18446744073709551615)",
    ] {
        assert!(main.contains(fragment), "{fragment}: {main}");
    }
    assert!(checked.contains("return (int)mk_fn"));
    assert!(checked.contains("#define MK_STDIN_BYTE() fgetc(stdin)"));
    assert!(checked.contains(
        "MK_STDIN_LOCK();\n    int status = mk_run_with_stdin();\n    MK_STDIN_UNLOCK();"
    ));
    assert!(!checked.contains("mk_os_init"));
    assert!(checked.contains("\\134\\060"));

    let p = program("fn main() {}");
    let empty = emit_c(&p, Mode::Checked).unwrap();
    for optional in [
        "MK_STDIN_BYTE",
        "fgetc(stdin)",
        "fwrite(",
        "mk_parallel_apply",
        "mk_os_init",
    ] {
        assert!(!empty.contains(optional), "{optional}");
    }
}

#[test]
fn host_abi_passes_signed_handles_and_explicit_extent_while_closed_release_refuses_io() {
    let p = program(
        r#"
        fn forward(handle: i64, view: &mut [u8]) -> i64 uses io {
            let n = view.len();
            os_read(handle, &mut view, 0, n)
        }
        fn main() uses io {
            let mut bytes = [0u8; 4];
            let mut empty = [0u8; 0];
            let transferred = os_read(-1, &mut bytes, 0, 4);
            let transferred = os_read(transferred, &mut empty, 0, 0);
            let transferred = forward(transferred, &mut bytes);
        }
    "#,
    );
    let checked = emit_c(&p, Mode::Checked).unwrap();
    assert!(
        checked.contains(
            "extern int64_t mk_os_read(int64_t, uint8_t *, uint64_t, uint64_t, uint64_t);"
        )
    );
    assert!(checked.contains("mk_os_init(argc, argv);"));
    let main = implementation(&checked, &p, "main");
    let reads: Vec<_> = main
        .lines()
        .filter(|line| line.contains("mk_os_read("))
        .collect();
    assert_eq!(reads.len(), 2);
    assert!(
        reads[0].contains("mk_i_signed(") && reads[0].contains(".data, UINT64_C(4)"),
        "{reads:?}"
    );
    assert!(reads[1].contains("(uint8_t *)0, UINT64_C(0)"), "{reads:?}");
    let forward = implementation(&checked, &p, "forward");
    assert!(
        forward
            .lines()
            .any(|line| line.contains("mk_os_read(") && line.contains(".data, ((*v1)).len")),
        "{forward}"
    );

    let refused = emit_c(&p, Mode::Release).unwrap_err();
    assert!(refused.iter().any(|d| {
        d.code == "C0102"
            && d.message
                .contains("native host calls require checked execution")
    }));
    let refused =
        emit_library(&p, Mode::Checked, &BTreeSet::from(["main".into()]), false).unwrap_err();
    assert!(
        refused
            .iter()
            .any(|d| d.code == "C0102" && d.message.contains("process-initialized host runtime"))
    );
}

#[test]
fn scratch_storage_is_private_to_the_call_and_keeps_the_return_value() {
    let p = program(
        r#"
        fn worker(a: &mut [u8], b: &mut [u8], c: &[u8]) -> u8 {
            a[0] = 12;
            b[0] = 21;
            a[0] +% b[0] +% (c.len() as u8)
        }
        fn main() -> u8 uses io {
            let c = [0u8; 0];
            worker(&mut scratch_bytes(4), &mut scratch_bytes(8), &c)
        }
    "#,
    );
    let checked = emit_c(&p, Mode::Checked).unwrap();
    let main = implementation(&checked, &p, "main");
    let allocated = |name| main.find(name).unwrap_or_else(|| panic!("{name}: {main}"));
    let call = format!("mk_fn{}(&", function(&p, "worker").0);
    assert!(
        allocated("scratch0 = calloc(UINT64_C(4), 1)")
            < allocated("scratch1 = calloc(UINT64_C(8), 1)")
    );
    assert!(allocated("scratch1 = calloc(UINT64_C(8), 1)") < allocated(&call));
    assert!(allocated(&call) < allocated("free(scratch0);"));
    assert!(allocated("free(scratch0);") < allocated("free(scratch1);"));
    assert!(main.contains(".data = &(uint8_t){0}, .len = UINT64_C(0)"));
    assert!(main.contains(".data = scratch0, .len = UINT64_C(4)"));
    assert!(main.contains(".data = scratch1, .len = UINT64_C(8)"));
    assert!(
        main.lines()
            .any(|line| line.trim_start().starts_with('v') && line.contains(&call))
    );
    assert!(!checked.contains("mk_os_init"));
}

#[test]
fn enum_and_signed_literal_patterns_lower_to_exact_carrier_values() {
    let p = program(
        r#"
        enum Route { Input, Output, Closed }
        fn route(input: Route) -> u8 {
            match input { Route::Closed => 255, Route::Input => 1, Route::Output => 9 }
        }
        fn signed(input: i16) -> u8 {
            match input { -1 => 7, -32768 => 8, 0 => 10, _ => 11 }
        }
        fn option(input: Option<i16>) -> i16 {
            match input { None => -1, Some(data) => data }
        }
        fn classify(input: bool) -> u8 {
            match input { false => 0, true => 255 }
        }
        fn main() {}
    "#,
    );
    let c = emit_c(&p, Mode::Checked).unwrap();
    let routes = implementation(&c, &p, "route");
    assert!(routes.contains(".tag == UINT32_C(2)") && routes.contains(".tag == UINT32_C(0)"));
    assert!(!routes.contains(".tag == UINT32_C(1)"), "{routes}");
    let signed = implementation(&c, &p, "signed");
    for word in [65535, 32768, 0] {
        assert!(signed.contains(&format!("== UINT64_C({word})")), "{signed}");
    }
    let option = implementation(&c, &p, "option");
    assert!(option.contains("!(v0).tag"));
    assert!(option.contains("= (v0).value"));
    let boolean = implementation(&c, &p, "classify");
    assert!(boolean.contains("if ((v0) == 0)"));
}
