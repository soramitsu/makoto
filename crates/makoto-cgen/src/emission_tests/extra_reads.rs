//! A skip passes over every subscript of the iterations that it proves, not only over the two
//! that the loop compares. The C guard has to cover the others as well.
use super::{core02::native, function, implementation, program};
use crate::{Mode, emit_library_bundle, target::Target};
use makoto_core::Program;

/// `z` is read beside the two streams, at a fixed subscript and at one that advances.
const LOOPS: &str = "
pub fn fixed(p: &[u8], z: &[u8], a: usize, b: usize, n: usize, c: usize) -> usize {
    let mut i = 0usize;
    while i < n decreases n - i {
        let other = z[c];
        if p[a + i] != p[b + i] { return i; }
        i += 1;
    }
    i + 1000
}
pub fn advancing(p: &[u8], z: &[u8], a: usize, b: usize, n: usize, c: usize) -> usize {
    let mut i = 0usize;
    while i < n decreases n - i {
        let other = z[c + i];
        if p[a + i] != p[b + i] { return i; }
        i += 1;
    }
    i + 1000
}
fn main() {}
";

/// The driver counts the loads from `z`. Its allocation has exactly the length of the slice.
/// An empty slice still has one readable byte, which the loop loads when a caller breaks its
/// contract.
const DRIVER: &str = r#"
int main(void) {
    enum { COUNT = 40, START = 5 };
    uint8_t page[2 * COUNT];
    for (int kind = 0; kind < 2; kind++) {
        const uint64_t last = kind ? START + COUNT : START + 1;
        const uint64_t lengths[] = {0, last - 1, last};
        for (int l = 0; l < 3; l++) for (uint64_t at = 0; at <= COUNT; at += 4) {
            memset(page, 7, sizeof page);
            if (at < COUNT) page[COUNT + at] = 9;
            uint8_t *data = calloc(lengths[l] ? lengths[l] : 1, 1);
            mk_slice_uint8_t p = {page, sizeof page}, z = {data, lengths[l]};
            mk_reads = 0;
            const uint64_t result = (kind ? ADVANCING : FIXED)(&p, &z, 0, COUNT, COUNT, START);
            printf("%d %d %d %d %d\n", kind, l, (int)at, (int)result, (int)mk_reads);
            free(data);
        }
    }
    return 0;
}
"#;

fn release() -> (Program, String) {
    let p = program(LOOPS);
    let modules = ["main".into()].into();
    let bundle = emit_library_bundle(&p, Mode::Release, &modules, Target::Portable).unwrap();
    (p, bundle.source)
}

#[test]
fn a_skip_checks_the_subscripts_beside_its_streams() {
    let (p, c) = release();
    for (name, guard) in [
        ("fixed", " && v5 < (*v1).len)"),
        (
            "advancing",
            " && read0 <= (*v1).len && shared <= (*v1).len - read0)",
        ),
    ] {
        let c = implementation(&c, &p, name);
        assert_eq!(c.matches(guard).count(), 1, "{name}\n{c}");
    }
}

/// A subscript outside `z` refuses the skip, so the loop loads in every iteration.
#[test]
fn a_loop_that_leaves_a_slice_beside_its_streams_runs_every_iteration() {
    let (p, c) = release();
    let load = "(*v1).data[";
    assert!(c.matches(load).count() >= 2, "{c}");
    let counted = c.replace(load, "(*v1).data[mk_reads++, ");
    let mut driver = DRIVER.to_owned();
    for name in ["fixed", "advancing"] {
        let id = function(&p, name).0;
        driver = driver.replace(&name.to_uppercase(), &format!("mk_fn{id}"));
    }
    let unit = format!("#include <stdint.h>\nstatic uint64_t mk_reads;\n{counted}{driver}");
    for sanitize in [false, true] {
        let out = native(&unit, &[], sanitize);
        assert!(
            out.status.success(),
            "sanitize={sanitize}, status={}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(text.lines().count(), 2 * 3 * 11);
        for line in text.lines() {
            let row: Vec<usize> = line.split(' ').map(|x| x.parse().unwrap()).collect();
            let [_, length, at, result, loads] = row[..] else {
                panic!("{line}")
            };
            assert_eq!(result, if at < 40 { at } else { 1040 }, "{line}");
            if length < 2 {
                assert_eq!(loads, (at + 1).min(40), "outside the slice: {line}");
            } else {
                assert!(loads <= 2, "inside the slice: {line}");
            }
        }
    }
}
