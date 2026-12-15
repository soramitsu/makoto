use super::{implementation, program};
use crate::{emit_c, Mode};

#[test]
fn release_factors_boolean_polynomials_and_preserves_shared_intermediates() {
    let p = program(
        r#"
        fn folded(x:u64, y:u64, z:u64) -> u64 {
            (x & y) ^ (x & z) ^ (x & y & z)
        }
        fn product(c:u64, d:u64, e:u64, f:u64) -> u64 {
            (c & e) ^ ((c & f) ^ (d & (e ^ f)))
        }
        fn shared(x:u64, y:u64, z:u64) -> u64 {
            let p = x & y;
            let q = x & z;
            let r = p ^ q;
            (p +% q) ^ r
        }
        fn main() {}
    "#,
    );
    let checked = emit_c(&p, Mode::Checked).unwrap();
    let release = emit_c(&p, Mode::Release).unwrap();
    let last = |name| {
        implementation(&release, &p, name)
            .lines()
            .rfind(|line| line.contains(" = "))
            .unwrap()
    };
    assert!(!implementation(&checked, &p, "folded").contains(" | "));
    assert!(last("folded").contains(" | ") && last("folded").contains(" & "));
    assert_eq!(last("product").matches(" ^ ").count(), 2);
    assert_eq!(last("product").matches(" & ").count(), 1);
    // Both products are still needed by the wrapping add.
    assert_eq!(
        implementation(&release, &p, "shared")
            .matches(" & ")
            .count(),
        2
    );
}

#[test]
fn six_inputs_can_cancel_but_a_seventh_resets_the_window() {
    let p = program(
        r#"
        fn six(a:u64, b:u64, c:u64, d:u64, e:u64, f:u64) -> u64 {
            (a ^ b ^ c ^ d ^ e ^ f) ^ f ^ e ^ d ^ c ^ b
        }
        fn seven(a:u64, b:u64, c:u64, d:u64, e:u64, f:u64, g:u64) -> u64 {
            (a ^ b ^ c ^ d ^ e ^ f ^ g) ^ g ^ f ^ e ^ d ^ c ^ b
        }
        fn main() {}
    "#,
    );
    let c = emit_c(&p, Mode::Release).unwrap();
    assert!(implementation(&c, &p, "six").contains(" = v0;"));
    assert!(!implementation(&c, &p, "seven").contains(" = v0;"));
}

#[test]
fn release_synthesizes_smaller_five_and_six_input_expressions() {
    let p = program(
        r#"
        fn five(a:u32,b:u32,c:u32,d:u32,e:u32) -> u32 {
            (a & b & (c ^ d)) ^ (a & b & e)
        }
        fn six(a:u32,b:u32,c:u32,d:u32,e:u32,f:u32) -> u32 {
            ((a | b) & (c ^ d) & e) ^ ((a | b) & (c ^ d) & f)
        }
        fn main() {}
        "#,
    );
    let release = emit_c(&p, Mode::Release).unwrap();
    for (name, leaves) in [("five", 5), ("six", 6)] {
        let last = implementation(&release, &p, name)
            .lines()
            .rfind(|line| line.contains(" = "))
            .unwrap();
        // The replacement uses each original input once and no intermediates.
        for i in 0..leaves {
            assert_eq!(last.matches(&format!("(v{i})")).count(), 1, "{last}");
        }
        let operations: usize = [" | ", " & ", " ^ "]
            .into_iter()
            .map(|op| last.matches(op).count())
            .sum();
        assert_eq!(operations, leaves - 1, "{last}");
    }
}

#[test]
fn materialized_mask_starts_a_new_window_after_32_values() {
    // Two leaves plus 30 operations fill the window. One more XOR
    // would recover the original first XOR if the window were retained.
    let chain = " ^ b".repeat(30);
    let p = program(&format!(
        "fn before(a:u32,b:u32) -> u32 {{ a{chain} }}
         fn after(a:u32,b:u32) -> u32 {{ a{chain} ^ b }}
         fn main() {{}}"
    ));
    let c = emit_c(&p, Mode::Release).unwrap();
    let last = |name| {
        implementation(&c, &p, name)
            .lines()
            .rfind(|line| line.contains(" = "))
            .unwrap()
    };
    assert!(last("before").contains(" = v0;"));
    assert!(last("after").contains(" ^ "));
}
