use super::*;

const ALIAS: &str = r#"
spec fn size(x:int) -> int { x * x }
fn test(x: u8, y: u8, n: usize) -> Option<usize>
    requires x == y
    requires n == size(x as int)
    requires n < 100
    ensures match result {
        Some(k) => k < 101 && size(y as int) < 101,
        None => false,
    }
{ Some(n) }
fn main() {}
"#;
const OBSERVATION: &str = r#"
spec fn valid(x:int) -> bool { x % 7 == 0 }
fn test(n:usize) -> Option<usize>
    requires valid(n as int + 1)
    ensures match result {
        Some(k) => k >= 0 && valid(1 + k as int),
        None => false,
    }
{ Some(n) }
fn main() {}
"#;
const SLICE: &str = r#"
fn test(a:&mut [u8], i:usize, n:usize) -> Option<usize>
    requires i < n && n < a.len()
    ensures match result {
        Some(k) => k <= a.len() && a.subrange(i,k).len() == n as int - i as int
            && a.subrange(i,k) == old(a).subrange(i,n),
        None => false,
    }
{ a[n] = 1; Some(n) }
fn main() {}
"#;

#[test]
fn a_scalar_alias_can_replace_a_call_only_with_equivalent_arguments() {
    exercise(
        ALIAS,
        &ALIAS.replace("requires x == y", "requires x <= y"),
        Class::Postcondition,
        Translation::FrameReturn,
    );
}
#[test]
fn a_positive_predicate_can_follow_a_reordered_sum_but_not_a_changed_sum() {
    exercise(
        OBSERVATION,
        &OBSERVATION.replace("1 + k", "2 + k"),
        Class::Postcondition,
        Translation::FrameReturn,
    );
}
#[test]
fn an_update_at_the_exclusive_end_leaves_the_subrange_unchanged() {
    exercise(
        SLICE,
        &SLICE.replace("a[n] =", "a[i] ="),
        Class::Postcondition,
        Translation::FrameReturn,
    );
}
