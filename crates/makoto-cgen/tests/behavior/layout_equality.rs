//! Padding and inactive payloads are unobservable in Core. This test gives the
//! native comparators different storage representations for the same Core values.
#[path = "native.rs"]
mod native;

use super::Layout;
use makoto_base::Span;
use makoto_core::{IntTy, Ty};
use makoto_validate::build::{ret_unit, FnBuilder, ProgramBuilder};

#[test]
fn equality_ignores_padding_and_inactive_option_payloads() {
    check_padding_and_inactive_option_payloads(false);
}

#[test]
#[cfg_attr(
    windows,
    ignore = "requires the optional Windows Clang ASan and UBSan runtimes"
)]
fn equality_ignores_padding_and_inactive_option_payloads_under_sanitizers() {
    check_padding_and_inactive_option_payloads(true);
}

fn check_padding_and_inactive_option_payloads(sanitize: bool) {
    let mut pb = ProgramBuilder::new("padded");
    let padded = pb.add_struct(
        "main",
        "Padded",
        &[("byte", Ty::Int(IntTy::U8)), ("word", Ty::Int(IntTy::U64))],
        true,
    );
    let main = pb.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    pb.set_entry(main);
    let program = pb.finish();
    makoto_validate::validate(&program).expect("well-formed layout fixture");

    let mut layout = Layout::new(&program);
    let structure = Ty::Struct(padded);
    let optional = Ty::Option(Box::new(Ty::Int(IntTy::U64)));
    let struct_name = layout.name(&structure, Span::DUMMY).unwrap();
    let option_name = layout.name(&optional, Span::DUMMY).unwrap();
    let equal_struct = layout
        .equality(&structure, "left", "right", Span::DUMMY)
        .unwrap();
    let equal_option = layout.equality(&optional, "a", "b", Span::DUMMY).unwrap();

    let source = format!(
        r#"
#include <stdint.h>
#include <stddef.h>
{types}
{helpers}
int main(void) {{
    {struct_name} left = {{.f0 = 9, .f1 = 42}}, right = {{.f0 = 9, .f1 = 42}};
    _Static_assert(offsetof({struct_name}, f1) > sizeof(left.f0), "fixture needs padding");
    unsigned char *x = (unsigned char *)&left, *y = (unsigned char *)&right;
    for (size_t i = sizeof(left.f0); i < offsetof({struct_name}, f1); ++i) {{
        x[i] = 0x22;
        y[i] = 0x99;
    }}
    if (x[sizeof(left.f0)] == y[sizeof(left.f0)]) return 1;
    if (!{equal_struct}) return 2;
    right.f1 = 43;
    if ({equal_struct}) return 3;

    {option_name} a = {{.tag = 0, .value = 11}}, b = {{.tag = 0, .value = 12}};
    if (!{equal_option}) return 4;
    a.tag = 1;
    if ({equal_option}) return 5;
    b.tag = 1;
    if ({equal_option}) return 6;
    b.value = 11;
    if (!{equal_option}) return 7;
    return 0;
}}
"#,
        types = layout.definitions,
        helpers = layout.helpers
    );
    let output = native::compile_and_run(&source, sanitize);
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
}

#[test]
fn scalar_array_equality_handles_every_lane_and_tail() {
    check_scalar_array_equality(false);
}

#[test]
#[cfg_attr(
    windows,
    ignore = "requires the optional Windows Clang ASan and UBSan runtimes"
)]
fn scalar_array_equality_handles_every_lane_and_tail_under_sanitizers() {
    check_scalar_array_equality(true);
}

fn check_scalar_array_equality(sanitize: bool) {
    use std::fmt::Write as _;

    let mut builder = ProgramBuilder::new("array_comparisons");
    let state = builder.add_enum("main", "State", &["Off", "On"]);
    let program = builder.finish();
    let mut layout = Layout::new(&program);
    let mut probes = String::new();
    for (element, len) in [
        (Ty::Bool, 17), (Ty::Int(IntTy::U8), 15), (Ty::Int(IntTy::I8), 16),
        (Ty::Int(IntTy::U16), 19), (Ty::Int(IntTy::I32), 9),
        (Ty::Int(IntTy::U64), 4), (Ty::Int(IntTy::I64), 5),
        (Ty::Enum(state), 3), (Ty::Enum(state), 4), (Ty::Enum(state), 17),
    ] {
        let member = if matches!(element, Ty::Enum(_)) { ".tag" } else { "" };
        let ty = Ty::Array(Box::new(element), len);
        let name = layout.name(&ty, Span::DUMMY).unwrap();
        let eq = layout.equality(&ty, "x.arr", "y.arr", Span::DUMMY).unwrap();
        writeln!(probes, r#"{{
    struct {{ unsigned char prefix; {name} arr; }} x = {{0}}, y = {{0}};
    for (size_t i = 0; i < {len}; ++i) x.arr.data[i]{member} = y.arr.data[i]{member} = i & 1;
    if (!{eq}) return 1;
    for (size_t i = 0; i < {len}; ++i) {{
        y.arr.data[i]{member} ^= 1;
        if ({eq}) return 2;
        y.arr.data[i]{member} ^= 1;
    }}
}}"#).unwrap();
    }
    let source = format!(
        "#include <stdint.h>\n#include <stddef.h>\n{}\n{}\nint main(void) {{\n{probes}return 0;\n}}",
        layout.definitions, layout.helpers
    );
    let run = native::compile_and_run(&source, sanitize);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}
