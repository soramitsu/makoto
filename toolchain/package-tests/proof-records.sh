# `test --native` has a record of each test and each example for both ways to
# run it, and an example whose stated outcome differs from the computed one
# says where, although its contract admits both.
. "$here/lib.sh"
manifest='[package]
name = "records"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[capabilities]
io = true'
file unit/Kamotsu.toml "$manifest"
file unit/src/main.mkt '
fn main() {}
fn set(a: &mut [u8; 2]) ensures a[0] == 1 { a[0] = 1; }
example set([0, 0] => [1, 2]);
example set([0, 0] => [0, 0]) forbids ();'
run --package unit --message-format json test

file records/Kamotsu.toml "$manifest"
file records/src/main.mkt 'mod calc;

use calc::id;

fn main() {}

#[test]
fn id_returns_its_argument() {
    let x = id(7);
    assert x == 7;
}'
file records/src/calc.mkt 'pub fn id(x: u64) -> u64 {
    x
}'
# The argument of the second example is evaluated once for both.
file records/src/calc.spec.mkt 'spec fn two() -> u64 {
    2
}

pub fn id(x: u64) -> u64
    ensures result == x;

example id(5) == 5;
example id(two()) != 3;'
json --package records test --native
grep -E '"kind":"(test|example|diagnostic)"' "$log/$step.out" | record 'the records'
must test "$(grep -cE '"kind":"(test|example)".*"mode":"native"' "$log/$step.out")" = 3
brief
