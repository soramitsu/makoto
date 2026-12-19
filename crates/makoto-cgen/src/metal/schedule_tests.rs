use super::{lower, lower_with_policy};
use crate::emission_tests::{function, program};

#[test]
fn interleaving_preserves_rotations_in_place_reads_and_final_cursor() {
    let p = program(
        r#"
        pub fn update(words: &mut [u64; 6], salt: u64) -> usize {
            let mut i: usize = 1;
            while i < 5 invariant i <= 5 decreases 5 - i {
                let x: u64 = words[i] ^ salt;
                words[i] = (x >> 16) | (x <<% 48);
                words[i] = words[i] +% salt;
                i += 1;
            }
            i
        }
        fn main() {}
        "#,
    );
    let item = p.func(function(&p, "update")).name.to_string();
    let serial = lower(&p, &item, false).unwrap();
    let cursor = serial
        .source
        .split_once("return ")
        .unwrap()
        .1
        .split_once(';')
        .unwrap()
        .0;
    let events = |line: &&str| line.contains("v0[") || line.contains("as_type<ulong>");
    let reference: Vec<_> = serial
        .source
        .lines()
        .map(str::trim)
        .filter(events)
        .take(5)
        .collect();
    // Read, rotate, write, read the updated element, then write again.
    assert!(reference[0].contains(" = v0["));
    assert!(reference[1].contains("as_type<uint2>"));
    assert!(reference[2].starts_with("v0["));
    assert!(reference[3].contains(" = v0["));
    assert!(reference[4].starts_with("v0["));

    for (policy, width) in [("interleave2", 2), ("interleave4", 4)] {
        let result = lower_with_policy(&p, &item, false, policy).unwrap();
        assert_eq!(result.ops, serial.ops);
        assert_eq!(result.params, serial.params);
        assert_eq!(result.result, serial.result);
        let source = result.source;
        assert_eq!(source.matches(" + ulong(1ul)").count(), 4);
        assert_eq!(source.matches(" < ulong(5ul)").count(), 5);
        assert!(source.contains(&format!("return {cursor};")));
        for lane in 1..width {
            let capture = format!("l{lane}_{cursor} = {cursor};");
            assert_eq!(source.matches(&capture).count(), 4 / width);
        }
        let mut actual = source.lines().map(str::trim).filter(events);
        for _ in 0..4 / width {
            for &event in &reference {
                for lane in (1..width).chain([0]) {
                    let line = actual.next().unwrap();
                    if lane == 0 {
                        assert_eq!(line, event);
                        continue;
                    }
                    let prefix = format!("l{lane}_");
                    assert_eq!(line.replace(&prefix, ""), event);
                    // Only the shared array base retains its original name.
                    let variables = line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
                    for name in variables.filter(|s| s.starts_with('v') || s.starts_with('l')) {
                        assert!(name == "v0" || name.starts_with(&prefix), "{line}");
                    }
                }
            }
        }
        assert_eq!(actual.next(), None);
    }
}

#[test]
fn dependencies_and_incomplete_groups_keep_the_serial_schedule() {
    let p = program(
        r#"
        pub fn prior(a: &mut [u32; 5]) {
            let mut i: usize = 1;
            while i < 5 invariant i <= 5 decreases 5 - i {
                a[i] = a[i - 1] +% 1;
                i += 1;
            }
        }
        pub fn shifted(a: &mut [u32; 5]) {
            let mut i: usize = 0;
            while i < 4 invariant i <= 4 decreases 4 - i {
                a[i + 1] = a[i] +% 1;
                i += 1;
            }
        }
        pub fn carry(a: &mut [u32; 4]) {
            let mut sum: u32 = 0;
            let mut i: usize = 0;
            while i < 4 invariant i <= 4 decreases 4 - i {
                sum = sum +% a[i];
                a[i] = sum;
                i += 1;
            }
        }
        pub fn odd(a: &mut [u32; 3]) {
            let mut i: usize = 0;
            while i < 3 invariant i <= 3 decreases 3 - i {
                a[i] = a[i] +% 1;
                i += 1;
            }
        }
        fn main() {}
        "#,
    );
    for name in ["prior", "shifted", "carry", "odd"] {
        let item = p.func(function(&p, name)).name.to_string();
        let serial = lower(&p, &item, false).unwrap();
        assert!(!serial.source.contains("for (;;)"), "{name}");
        for policy in ["interleave2", "interleave4"] {
            let result = lower_with_policy(&p, &item, false, policy).unwrap();
            assert_eq!(result.source, serial.source, "{name} with {policy}");
            assert_eq!(result.ops, serial.ops);
        }
    }
}

const CALLS: &str = r#"
    fn update(a: &mut [u64; 4], b: &[u64; 4], c: &[u64; 4]) {
        let mut i: usize = 0;
        while i < 4 invariant i <= 4 decreases 4 - i {
            let x: u64 = a[i] ^ b[i];
            let y: u64 = (x >> 16) | (x <<% 48);
            a[i] = y +% c[i];
            i += 1;
        }
    }
    pub fn run() -> u64 {
        let key: [u64; 4] = [9; 4];
        let mut a: [u64; 4] = [1; 4];
        let mut b: [u64; 4] = [2; 4];
        let mut c: [u64; 4] = [3; 4];
        let mut d: [u64; 4] = [4; 4];
        update(&mut a, &key, &key);
        update(&mut b, &key, &key);
        update(&mut c, &key, &key);
        update(&mut d, &key, &key);
        a[0] ^ b[0] ^ c[0] ^ d[0]
    }
    fn main() {}
"#;

#[test]
fn calls_share_readonly_arrays_and_preserve_argument_and_rotation_order() {
    let p = program(CALLS);
    let item = p.func(function(&p, "run")).name.to_string();
    let callee = function(&p, "update").0;
    let serial = lower(&p, &item, false).unwrap();
    let args: Vec<_> = serial
        .source
        .lines()
        .filter_map(|line| {
            line.trim()
                .strip_prefix(&format!("mk_device_{callee}("))?
                .strip_suffix(");")
        })
        .collect();
    assert_eq!(args.len(), 4);
    for (policy, width) in [("calls2", 2), ("calls4", 4)] {
        let result = lower_with_policy(&p, &item, false, policy).unwrap();
        assert_eq!(result.ops, serial.ops);
        assert_eq!(result.params, serial.params);
        assert_eq!(result.result, serial.result);
        let name = format!("mk_batch{width}_{callee}");
        let (helpers, entry) = result.source.split_once("mk_entry(").unwrap();
        assert_eq!(helpers.matches(&format!("void {name}(")).count(), 1);
        assert_eq!(entry.matches(&name).count(), 4 / width);
        assert!(!entry.contains("mk_device_"));
        for group in args.chunks_exact(width) {
            assert!(entry.contains(&format!("{name}({});", group.join(", "))));
        }
        let body = helpers
            .split_once(&format!("void {name}("))
            .unwrap()
            .1
            .split_once("\n}")
            .unwrap()
            .0;
        let rotations: Vec<_> = body
            .lines()
            .map(str::trim)
            .filter(|s| s.contains("as_type<ulong>"))
            .collect();
        assert_eq!(rotations.len(), 4 * width);
        for row in rotations.chunks_exact(width) {
            assert!(row[0].starts_with('v'));
            for (lane, instr) in row.iter().enumerate().skip(1) {
                let prefix = format!("l{lane}_");
                assert!(instr.starts_with(&prefix));
                assert!(instr.contains(&format!("as_type<uint2>({prefix}v")));
                assert_eq!(instr.replace(&prefix, ""), row[0]);
            }
        }
    }
}

#[test]
fn call_dependencies_borrowed_writes_and_branches_prevent_batching() {
    let first = "update(&mut a, &key, &key);";
    let second = "update(&mut b, &key, &key);";
    let third = "update(&mut c, &key, &key);";
    let fourth = "update(&mut d, &key, &key);";
    let repeated = CALLS
        .replace(second, first)
        .replace(third, first)
        .replace(fourth, first);
    let read_after_write = CALLS
        .replace(second, "update(&mut b, &a, &key);")
        .replace(third, "update(&mut c, &b, &key);")
        .replace(fourth, "update(&mut d, &c, &key);");
    let write_after_read = CALLS
        .replace(first, "update(&mut a, &b, &key);")
        .replace(second, "update(&mut b, &c, &key);")
        .replace(third, "update(&mut c, &d, &key);");
    let borrowed = CALLS
        .replace(
            "pub fn run()",
            "pub fn run(out: &mut [u64; 4], other: &mut [u64; 4])",
        )
        .replace("&mut b,", "&mut out,")
        .replace("&mut d,", "&mut other,");
    let branch = CALLS.replace("a[i] = y +% c[i];", "if y != 0 { a[i] = y +% c[i]; }");
    for (case, source) in [
        ("repeated writes", repeated),
        ("read after write", read_after_write),
        ("write after read", write_after_read),
        ("borrowed output", borrowed),
        ("branch", branch),
    ] {
        let p = program(&source);
        let item = p.func(function(&p, "run")).name.to_string();
        let serial = lower(&p, &item, false).unwrap();
        for policy in ["calls2", "calls4"] {
            let result = lower_with_policy(&p, &item, false, policy).unwrap();
            assert_eq!(result.source, serial.source, "{case} with {policy}");
            assert_eq!(result.ops, serial.ops);
        }
    }
}
