//! Signed and mixed-sign casts must keep the first failing source span in checked mode.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::{fs, process::Command};

#[test]
fn signed_narrowing_then_signed_to_unsigned_preserves_first_fault() {
    const SOURCE: &str =
        "fn convert(x: i64) -> u8 {\n    let narrow = x as i16;\n    narrow as u8\n}\nfn main() {}";
    let p = check_package(
        &[("src/main.mkt", SOURCE.as_bytes())],
        &Options {
            package: "casts".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "convert").unwrap();
    let dir = common::Dir::new("signed-cast");
    let host = r#"
int main(int argc, char **argv) {
    uint64_t word;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'a': word=32768; break;
        case 'b': word=UINT64_C(0)-32769; break;
        case 'c': word=UINT64_C(0)-32768; break;
        case 'd': word=UINT64_MAX; break;
        case 'e': word=256; break;
        case 'f': word=32767; break;
        default: return CALL(0) != 0 || CALL(255) != 255;
    }
    return CALL(word) != (uint8_t)word;
}"#
    .replace("CALL", &format!("mk_fn{id}"));
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&p, mode).unwrap();
        fs::write(
            dir.path().join("cast.c"),
            format!("#define main package_main\n{c}\n#undef main\n{host}"),
        )
        .unwrap();
        assert!(Command::new("cc")
            .current_dir(dir.path())
            .args([
                "-std=c11",
                "-O2",
                "-fno-wrapv",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "cast.c",
                "-o",
                "cast"
            ])
            .status()
            .unwrap()
            .success());
        let exe = dir.path().join("cast");
        assert!(Command::new(&exe).status().unwrap().success());
        for arg in ["a", "b", "c", "d", "e", "f"] {
            let got = Command::new(&exe).arg(arg).output().unwrap();
            if mode == Mode::Checked {
                let expr = if matches!(arg, "a" | "b") {
                    "let narrow = x as i16;"
                } else {
                    "narrow as u8"
                };
                let start = SOURCE.find(expr).unwrap();
                let suffix = format!(".overflow.1 src/main.mkt:{start}..{}\n", start + expr.len());
                assert_eq!(got.status.code(), Some(102));
                assert!(
                    String::from_utf8_lossy(&got.stderr).ends_with(&suffix),
                    "{got:?}"
                );
            } else {
                assert!(got.status.success());
            }
        }
    }
}
