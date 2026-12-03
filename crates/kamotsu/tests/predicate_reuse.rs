//! Count executions of predicates in native code across immutable and mutable call paths.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::process::Command;

const SOURCE: &str = r#"
fn scan(data: &[u8], start: usize, end: usize) -> bool {
    let mut i = start;
    while i < end invariant i <= end decreases end - i {
        let byte = data[i];
        if byte == 254 { return data[data.len()] == 0; }
        if byte == 255 { return false; }
        i += 1;
    }
    true
}
fn one(bytes: &[u8], enabled: bool) -> u64 {
    if enabled && scan(&bytes, 0, bytes.len()) { 1 } else { 0 }
}
fn forward(bytes: &[u8], enabled: bool) -> u64 { one(&bytes, enabled) }
fn batch(bytes: &[u8], count: usize, enabled: bool) -> u64 {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < count invariant i <= count decreases count - i {
        total += forward(&bytes, enabled);
        i += 1;
    }
    total
}
fn keys(a: &[u8], b: &[u8], start: usize, count: usize) -> u64 {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < count invariant i <= count decreases count - i {
        if scan(&a, 0, a.len()) { total += 1; }
        if scan(&b, 0, b.len()) { total += 2; }
        if scan(&a, 1, a.len()) { total += 4; }
        if scan(&a, start, a.len()) { total += 8; }
        i += 1;
    }
    total
}
fn write_between(bytes: &mut [u8]) -> u64 {
    let before = one(&bytes, true);
    bytes[0] = 255;
    let after = one(&bytes, true);
    before * 2 + after
}
fn observable(bytes: &[u8]) -> bool uses io {
    let mut i = 0usize;
    while i < bytes.len() invariant i <= bytes.len() decreases bytes.len() - i {
        print_uint(bytes[i] as u64);
        i += 1;
    }
    true
}
fn change(bytes: &mut [u8]) -> bool {
    let mut i = 0usize;
    while i < bytes.len() invariant i <= bytes.len() decreases bytes.len() - i {
        bytes[i] = bytes[i] +% 1;
        i += 1;
    }
    bytes[0] != 0
}
fn read_effects(bytes: &[u8], count: usize) -> u64 uses io {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < count invariant i <= count decreases count - i {
        if observable(&bytes) { total += 1; }
        i += 1;
    }
    total
}
fn effects(bytes: &mut [u8], count: usize) -> u64 uses io {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < count invariant i <= count decreases count - i {
        if observable(&bytes) { total += 1; }
        let changed = change(&mut bytes);
        if changed { total += 1; }
        i += 1;
    }
    total
}
fn before(bytes: &[u8], divisor: usize) -> u64 {
    let count = 9usize / divisor;
    batch(&bytes, count, true)
}
fn reinitialized(count: usize) -> u64 {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < count invariant i <= count decreases count - i {
        let byte = if i == 1 { 255u8 } else { 0u8 };
        let bytes = [byte, 7u8];
        total += one(&bytes, true);
        i += 1;
    }
    total
}
fn main() -> u8 {
    let bytes = [0u8, 7u8];
    let mut total = 0u64;
    let mut i = 0usize;
    while i < 4 invariant i <= 4 decreases 4 - i {
        total += forward(&bytes, true);
        i += 1;
    }
    if total == 4 { 0 } else { 1 }
}
"#;

// Every call goes through the normal emitted C entry point. Inputs that use the same
// backing storage with different contents would expose any cache retained across calls.
const HOST: &str = r#"
int main(int argc, char **argv) {
    uint8_t first[] = {1, 2}, second[] = {6, 7};
    mk_slice_uint8_t a = {first, 2}, b = {second, 2};
    if (argc < 2) return 10;
    switch (argv[1][0]) {
    case 'a': {
        first[0] = 254;
        if (BATCH(&a, 0, 1) != 0 || BATCH(&a, 8, 0) != 0 || scans != 0) return 11;
        first[0] = 0;
        if (BATCH(&a, 1, 1) != 1 || scans != 1) return 12;
        if (BATCH(&a, 8, 1) != 8 || scans != 2) return 13;
        first[0] = 255;
        if (BATCH(&a, 8, 1) != 0 || scans != 3) return 14;
        uint8_t *allocation = malloc(2);
        if (!allocation) return 15;
        memcpy(allocation, second, 2);
        a.data = allocation;
        if (BATCH(&a, 8, 1) != 8 || scans != 4) return 16;
        free(allocation);
        return 0;
    }
    case 'k':
        first[0] = 255;
        if (KEYS(&a, &b, 0, 5) != 30 || scans != 8) return 21;
        if (KEYS(&a, &b, 1, 3) != 42 || scans != 14) return 22;
        return 0;
    case 'w':
        return WRITE_BETWEEN(&a) != 2 || first[0] != 255 || scans != 2;
    case 'e':
        a.len = 1;
        return EFFECTS(&a, 3) != 6 || first[0] != 4 || observations != 3 || changes != 3;
    case 'i':
        a.len = 1;
        return READ_EFFECTS(&a, 3) != 3 || observations != 3;
    case 'l':
        return package_main() != 0 || scans != 1 || REINITIALIZED(4) != 3 || scans != 5;
    case 'd':
        first[1] = 254;
        DIRECT(&a, 0, a.len);
        return 31;
    case 'f':
        first[1] = 254;
        BATCH(&a, 8, 1);
        return 32;
    case 'p':
        first[0] = 254;
        BEFORE(&a, 0);
        return 33;
    default: return 34;
    }
}"#;

#[test]
fn lazy_pure_calls_reuse_only_their_immutable_inputs() {
    let program = check_package(
        &[("src/main.mkt", SOURCE.as_bytes())],
        &Options {
            package: "predicate".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = |name: &str| {
        program
            .fns
            .iter()
            .position(|f| f.name.name == name)
            .unwrap()
    };
    let host = [
        ("BATCH", "batch"),
        ("KEYS", "keys"),
        ("WRITE_BETWEEN", "write_between"),
        ("READ_EFFECTS", "read_effects"),
        ("EFFECTS", "effects"),
        ("REINITIALIZED", "reinitialized"),
        ("DIRECT", "scan"),
        ("BEFORE", "before"),
    ]
    .into_iter()
    .fold(HOST.to_owned(), |out, (label, name)| {
        out.replace(label, &format!("mk_fn{}", id(name)))
    });
    let dir = common::Dir::new("predicate-reuse");
    let binary = dir.path().join("predicate");
    for mode in [Mode::Checked, Mode::Release] {
        let generated = emit_c(&program, mode).unwrap();
        let mut c = String::from(
            "#define main package_main\nstatic unsigned scans, observations, changes;\n",
        );
        let counters = [
            (id("scan"), "scans"),
            (id("observable"), "observations"),
            (id("change"), "changes"),
        ]
        .map(|(id, counter)| (format!(" mk_fn{id}("), counter));
        let mut inserts = 0;
        for line in generated.lines() {
            c.push_str(line);
            c.push('\n');
            if line.starts_with("static ") && line.ends_with(" {") {
                if let Some((_, counter)) = counters.iter().find(|(name, _)| line.contains(name)) {
                    c.push_str(&format!("    ++{counter};\n"));
                    // This test-only marker also counts calls cut short by a checked fault.
                    if *counter == "scans" {
                        c.push_str("    fputc('S', stdout);\n");
                    }
                    inserts += 1;
                }
            }
        }
        assert_eq!(inserts, 3);
        c.push_str("#undef main\n");
        c.push_str(&host);
        std::fs::write(dir.path().join("predicate.c"), c).unwrap();
        let cc = Command::new("cc")
            .current_dir(dir.path())
            .args([
                "-std=c11",
                "-O2",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                "predicate.c",
                "-o",
                "predicate",
            ])
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = |case| Command::new(&binary).arg(case).output().unwrap();
        for (case, stdout) in [
            ("all", "SSSS"),
            ("keys", "SSSSSSSSSSSSSS"),
            ("write", "SS"),
            ("effects", "123"),
            ("io", "111"),
            ("local", "SSSSS"),
        ] {
            let out = run(case);
            assert_eq!(out.status.code(), Some(0), "{mode:?} {case} {out:?}");
            assert_eq!(out.stdout, stdout.as_bytes(), "{case}");
            assert!(out.stderr.is_empty());
        }
        if mode == Mode::Checked {
            let direct = run("direct");
            assert_eq!(direct.status.code(), Some(101));
            assert_eq!(direct.stdout, b"S");
            assert!(String::from_utf8_lossy(&direct.stderr).contains(".bounds."));
            assert_eq!(direct, run("fault"), "same first fault and source location");
            let before = run("prior");
            assert_eq!(before.status.code(), Some(103));
            assert!(
                before.stdout.is_empty(),
                "predicate ran before checked division"
            );
            assert!(String::from_utf8_lossy(&before.stderr).contains(".div_zero."));
        }
    }
}
