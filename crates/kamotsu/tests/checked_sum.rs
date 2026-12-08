//! Check both signs of overflow at each individual arithmetic site.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

#[test]
fn signed_add_and_subtract_preserve_fault_order_and_release_words() {
    const HOST: &str = r#"
int main(int argc, char **argv) {
    WORD min = (WORD)(UINT64_C(1) << (WIDTH - 1));
    WORD max = min - 1, minus_one = (WORD)UINT64_MAX;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'p': return CALL(max, 1, 1) != max;
        case 'n': return CALL(min, minus_one, minus_one) != min;
        case 'a': return CALL(max, 0, minus_one) != min;
        case 'b': return CALL(min, 0, 1) != max;
        default: return CALL(max, min, minus_one) != 0 || CALL(min, 0, 0) != min || CALL(max, 0, 0) != max;
    }
}"#;
    let dir = common::Dir::new("checked-sum");
    for width in [32, 64] {
        let source=format!("fn combine(a: i{width}, b: i{width}, c: i{width}) -> i{width} {{\n    let first = a + b;\n    first - c\n}}\nfn main() {{}}\n");
        let p = check_package(
            &[("src/main.mkt", source.as_bytes())],
            &Options {
                package: "sums".into(),
                granted: None,
            },
        )
        .unwrap()
        .program;
        let id = p.fns.iter().position(|f| f.name.name == "combine").unwrap();
        let host = HOST
            .replace("WORD", &format!("uint{width}_t"))
            .replace("WIDTH", &width.to_string())
            .replace("CALL", &format!("mk_fn{id}"));
        for mode in [Mode::Checked, Mode::Release] {
            let code = emit_c(&p, mode).unwrap();
            assert_eq!(
                code.contains("static inline int mk_signed_sum_overflows("),
                mode == Mode::Checked
            );
            fs::write(
                dir.path().join("sum.c"),
                format!("#define main package_main\n{code}\n#undef main\n{host}"),
            )
            .unwrap();
            for portable in [false, true] {
                let mut cc = Command::new("cc");
                cc.current_dir(dir.path()).args([
                    "-std=c11",
                    "-O2",
                    "-fno-wrapv",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                ]);
                if portable {
                    cc.arg("-DMK_SUM_TEST_PORTABLE=1");
                }
                assert!(cc.args(["sum.c", "-o", "sum"]).status().unwrap().success());
                let exe = dir.path().join("sum");
                assert!(Command::new(&exe).status().unwrap().success());
                for which in ["p", "n", "a", "b"] {
                    let result = Command::new(&exe).arg(which).output().unwrap();
                    if mode == Mode::Checked {
                        assert_eq!(result.status.code(), Some(102));
                        let expression = if matches!(which, "p" | "n") {
                            "let first = a + b;"
                        } else {
                            "first - c"
                        };
                        let start = source.find(expression).unwrap();
                        let expected = format!(
                            ".overflow.1 src/main.mkt:{start}..{}\n",
                            start + expression.len()
                        );
                        assert!(
                            String::from_utf8_lossy(&result.stderr).ends_with(&expected),
                            "{result:?}"
                        );
                    } else {
                        assert!(result.status.success());
                    }
                }
            }
        }
    }
}
