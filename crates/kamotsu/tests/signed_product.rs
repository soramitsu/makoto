mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

#[test]
fn signed_products_preserve_the_first_fault_and_wrapped_release_result() {
    const SOURCE: &str = "fn twice(a: i64, b: i64, c: i64) -> i64 {\n    let first = a * b;\n    first * c\n}\nfn main() {}";
    let p = check_package(
        &[("src/main.mkt", SOURCE.as_bytes())],
        &Options {
            package: "products".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "twice").unwrap();
    let dir = common::Dir::new("signed-product");
    let host = r#"
int main(int argc, char **argv) {
    uint64_t min = UINT64_C(1) << 63;
    uint64_t minus_one = UINT64_MAX;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'a': return CALL(min, minus_one, minus_one) != min;
        case 'b': return CALL(min, 1, minus_one) != min;
        default: return CALL(min, 1, 1) != min || CALL(min + 1, minus_one, 1) != min - 1 ||
                        CALL(min, 0, min) != 0 || CALL(min / 2, UINT64_MAX - 1, 1) != min;
    }
}"#
    .replace("CALL", &format!("mk_fn{id}"));
    for mode in [Mode::Checked, Mode::Release] {
        let code = emit_c(&p, mode).unwrap();
        fs::write(
            dir.path().join("products.c"),
            format!("#define main package_main\n{code}\n#undef main\n{host}"),
        )
        .unwrap();
        for portable in [false, true] {
            let mut cc = Command::new("cc");
            cc.current_dir(dir.path()).args([
                "-std=c11",
                "-O2",
                "-fno-wrapv",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
            ]);
            if portable {
                cc.arg("-DMK_MUL_TEST_PORTABLE=1");
            }
            assert!(cc
                .args(["products.c", "-o", "products"])
                .status()
                .unwrap()
                .success());
            let exe = dir.path().join("products");
            assert!(Command::new(&exe).status().unwrap().success());
            for (arg, expression) in [("a", "let first = a * b;"), ("b", "first * c")] {
                let result = Command::new(&exe).arg(arg).output().unwrap();
                if mode == Mode::Checked {
                    assert_eq!(result.status.code(), Some(102));
                    let start = SOURCE.find(expression).unwrap();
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
