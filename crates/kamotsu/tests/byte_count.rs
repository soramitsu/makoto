//! Batched predicate counts leave out-of-domain operations to their original sites.
mod common;
use makoto_cgen::{Mode, emit_c};
use makoto_core::Program;
use makoto_front::{Options, check_package};
use std::{fs, process::Command};

const SOURCE: &str = r#"
fn tally(data: &[u8], start: usize, end: usize, needle: u8, seed: u8) -> u8 {
    let mut n = seed;
    let mut i = start;
    while i < end
        decreases end - i
    {
        if data[i] == needle { n += 1; }
        i += 1;
    }
    n
}
fn main() {}
"#;

fn program(source: &str) -> (Program, usize) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "tally".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "tally").unwrap();
    (p, id)
}

fn native_driver(dir: &common::Dir, c: &str, driver: &str) -> std::path::PathBuf {
    let path = dir.path().join("count.c");
    fs::write(
        &path,
        format!("#define main package_main\n{c}\n#undef main\n{driver}"),
    )
    .unwrap();
    let exe = dir.path().join("count");
    let build = Command::new("cc")
        .args(["-std=c11", "-O2", "-fsanitize=address,undefined"])
        .arg(&path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    exe
}

#[test]
fn accepts_byte_predicates_and_rejects_other_effects() {
    for op in ["==", "!=", "<", "<=", ">", ">="] {
        let (p, _) = program(&SOURCE.replace("== needle", &format!("{op} needle")));
        assert!(
            emit_c(&p, Mode::Checked)
                .unwrap()
                .contains("uint8_t matches = 0")
        );
    }
    for src in [
        SOURCE.replace("data[i]", "data[start]"),
        SOURCE.replace("n += 1", "n += 2"),
        SOURCE.replace("i += 1", "i += 2"),
        SOURCE.replace("n += 1", "n += 1; let other = data[end]"),
        SOURCE.replace("== needle", "== n"),
        SOURCE
            .replace(
                "let mut n = seed;",
                "let mut seen = seed; let mut n = seed;",
            )
            .replace("n += 1;", "n += 1; seen = n;")
            .replace("    n\n}", "    seen\n}"),
    ] {
        let (p, _) = program(&src);
        assert!(
            !emit_c(&p, Mode::Release)
                .unwrap()
                .contains("uint8_t matches = 0")
        );
    }
}

#[test]
fn counts_and_fault_order_match_scalar_execution() {
    let dir = common::Dir::new("count-bytes");
    let host = r#"
int main(int argc, char **argv) {
    uint8_t bytes[265] = {0};
    mk_slice_uint8_t d = {bytes, 265};
    if (argc > 1) {
        unsigned seed = 255;
        d.len = 1;
        bytes[0] = argv[1][0] == 'o' ? 99 : 0;
        uint8_t n = TALLY(&d, 0, 20, 99, seed);
        return n != (uint8_t)(seed + 20 * (bytes[0] == 99));
    }
    for (unsigned n = 0; n <= 145; ++n) {
        for (unsigned style = 0; style < 5; ++style) {
            unsigned start = n % 5, seed = 7;
            unsigned current = seed;
            for (unsigned i = 0; i < n; ++i) {
                int hit = style == 0 || (style == 1 && i < 15) || (style == 2 && i == 33) || (style == 3 && i % 3 == 0);
                bytes[1+i] = hit ? 99 : 223;
                if (i >= start && (bytes[1+i] CMP 99)) ++current;
            }
            mk_slice_uint8_t part = {bytes+1, n};
            uint8_t actual = TALLY(&part, start, n, 99, seed);
            uint8_t expected = (uint8_t)current;
            if (actual != expected) return 1;
        }
    }
    return 0;
}"#;
    for mode in [Mode::Checked, Mode::Release] {
        for (bits, op) in [(8, "=="), (8, "!="), (8, ">="), (16, "==")] {
            let source = SOURCE
                .replace("== needle", &format!("{op} needle"))
                .replace("data: &[u8]", &format!("data: &[u{bits}]"))
                .replace("needle: u8", &format!("needle: u{bits}"));
            let (p, id) = program(&source);
            let c = emit_c(&p, mode).unwrap();
            assert!(c.contains("matches = 0"));
            let driver = host
                .replace("uint8_t bytes", &format!("uint{bits}_t bytes"))
                .replace("mk_slice_uint8_t", &format!("mk_slice_uint{bits}_t"))
                .replace("TALLY", &format!("mk_fn{id}"))
                .replace("CMP", op);
            let exe = native_driver(&dir, &c, &driver);
            let normal = Command::new(&exe).output().unwrap();
            assert!(normal.status.success(), "{normal:?}");
            if op == "==" {
                for (arg, code, reason) in
                    [("bounds", 101, ".bounds."), ("overflow", 102, ".overflow.")]
                {
                    let result = Command::new(&exe).arg(arg).output().unwrap();
                    if mode == Mode::Checked {
                        assert_eq!(result.status.code(), Some(code), "{result:?}");
                        assert!(String::from_utf8_lossy(&result.stderr).contains(reason));
                    } else {
                        assert!(result.status.success(), "{result:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn typed_counts_preserve_comparison_order_and_signed_seeds() {
    use makoto_core::IntTy;

    let dir = common::Dir::new("typed-counts");
    // Compare against C values in their mathematical type. The generated ABI
    // represents even signed elements and counters as unsigned bit patterns.
    let driver = r#"
int main(int argc, char **argv) {
    SAMPLE levels[] = {LOW, LOW + 1, HIGH / 2, HIGH - 1, HIGH, 0, 1};
    CARRIER storage[163];
    COLLECTION
    for (unsigned i = 0; i < 161; ++i)
        data.data[i] = (CARRIER)levels[i % 7];
    if (argc > 1) {
        /* A negative seed can also overflow after crossing zero inside a batch. */
        int seed = argv[1][0] == 'n' ? -1 : 126;
        uint8_t value = TALLY(&data, 0, 161, (CARRIER)LOW, (uint8_t)seed);
        return value != (uint8_t)(seed + 161);
    }
    const unsigned starts[] = {0, 1, 7, 16, 65, 161, 162};
    const unsigned lengths[] = {0, 1, 15, 16, 17, 63, 64, 65, 129, 161};
    for (unsigned a = 0; a < sizeof starts / sizeof *starts; ++a)
        for (unsigned b = 0; b < sizeof lengths / sizeof *lengths; ++b)
            for (unsigned t = 0; t < 7; ++t) {
                unsigned start = starts[a], end = lengths[b];
                int expected = -100;
                for (unsigned i = start; i < end; ++i)
                    expected += levels[i % 7] >= levels[t];
                uint8_t result = TALLY(&data, start, end, (CARRIER)levels[t], (uint8_t)-100);
                if (result != (uint8_t)expected) return 2;
            }
    return 0;
}
"#;
    for (idx, ty) in IntTy::ALL.into_iter().enumerate() {
        let bits = ty.bits();
        let carrier = format!("uint{bits}_t");
        let (sample, low, high) = if ty.signed() {
            (
                format!("int{bits}_t"),
                format!("INT{bits}_MIN"),
                format!("INT{bits}_MAX"),
            )
        } else {
            (carrier.clone(), "0".to_owned(), format!("UINT{bits}_MAX"))
        };
        let (collection, input, predicate) = if idx % 2 == 0 {
            (
                format!("mk_a161_{carrier} data;"),
                format!("&[{ty}; 161]"),
                "needle <= data[i]",
            )
        } else {
            (
                format!("mk_slice_{carrier} data = {{storage + 1, 161}};"),
                format!("&[{ty}]"),
                "data[i] >= needle",
            )
        };
        let source = SOURCE
            .replace("&[u8]", &input)
            .replace("needle: u8", &format!("needle: {ty}"))
            .replace("seed: u8) -> u8", "seed: i8) -> i8")
            .replace("data[i] == needle", predicate);
        let (program, id) = program(&source);
        let host = driver
            .replace("TALLY", &format!("mk_fn{id}"))
            .replace("COLLECTION", &collection)
            .replace("SAMPLE", &sample)
            .replace("CARRIER", &carrier)
            .replace("LOW", &low)
            .replace("HIGH", &high);
        for mode in [Mode::Checked, Mode::Release] {
            let c = emit_c(&program, mode).unwrap();
            assert!(c.contains("matches = 0"), "{ty} {mode:?}");
            let exe = native_driver(&dir, &c, &host);
            let run = Command::new(&exe).output().unwrap();
            assert!(run.status.success(), "{ty} {mode:?} {run:?}");
            for arg in ["positive-seed", "negative-seed"] {
                let overflow = Command::new(&exe).arg(arg).output().unwrap();
                if mode == Mode::Checked {
                    assert_eq!(overflow.status.code(), Some(102), "{overflow:?}");
                    assert!(String::from_utf8_lossy(&overflow.stderr).contains(".overflow."));
                } else {
                    assert!(overflow.status.success(), "{overflow:?}");
                }
            }
        }
    }
}

#[test]
fn counts_across_full_sixteen_bit_partial_sums() {
    let dir = common::Dir::new("count-chunks");
    let source = SOURCE
        .replace("&[u8]", "&[i16]")
        .replace("needle: u8", "needle: i16")
        .replace("seed: u8) -> u8", "seed: usize) -> usize");
    let (program, id) = program(&source);
    let driver = r#"
int main(void) {
    static uint16_t values[2 * UINT16_MAX + 3];
    mk_slice_uint16_t data = {values, sizeof values / sizeof *values};
    const unsigned limits[] = {65534, 65535, 65536, 131070, 131071, 131072};
    for (unsigned k = 0; k < sizeof limits / sizeof *limits; ++k) {
        unsigned end = limits[k];
        if (TALLY(&data, 0, end, 0, 7) != 7 + end) return 1;
        if (TALLY(&data, 1, end + 1, UINT16_MAX, 7) != 7) return 2;
    }
    values[65534] = values[65535] = values[131070] = UINT16_MAX;
    return TALLY(&data, 0, data.len, UINT16_MAX, 7) != 10;
}
"#
    .replace("TALLY", &format!("mk_fn{id}"));
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&program, mode).unwrap();
        assert!(c.contains("uint16_t matches = 0"));
        let exe = native_driver(&dir, &c, &driver);
        let run = Command::new(exe).output().unwrap();
        assert!(run.status.success(), "{run:?}");
    }
}
