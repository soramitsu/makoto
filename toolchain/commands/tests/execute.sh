# The commands that make a program or run one: `build`, `run`, `test`.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
capable() { printf '\n[capabilities]\n' >> "$1/Kamotsu.toml"; shift; for name do echo "$name = true"; done >> "$dir/Kamotsu.toml"; }
profile=makoto-linear/4 language=0.2.0
package good good -
capable good io
file good/src/main.mkt 'fn add(a: u8, b: u8) -> u8
    requires a <= 100 && b <= 100
    ensures result == a + b
{
    a + b
}

#[test]
fn adds() { let sum = add(2, 3); assert sum == 5; }

fn main() -> u8 uses io {
    print_bytes(b"made by a test\n");
    add(3, 4)
}'
cd good
run build
json build
tree target
status=0
target/debug/good > ../out 2>&1 || status=$?
note "the program ended with $status"
show ../out
run run
json run
run test
json test
run test --coverage-report ../coverage.json
show ../coverage.json
run test --sched-seed 7
run run --sched-seed 7 --alloc-fail-at 3
run run --sched-seed
run run --sched-seed word
run run --alloc-fail-at 0
run run --what
run test --world
run test --sanitize
run why --rebuild goals
json why --rebuild goals
run build
run why --rebuild goals
note 'The same program after a change that its proofs do not notice'
edit src/main.mkt 'made by a test' 'made by the test'
run build
run why --rebuild native
status=0
target/debug/good > ../out 2>&1 || status=$?
note "the program ended with $status"
show ../out
cd ..

note 'A test that finds no memory, on request'
package memory memory value
capable memory alloc
file memory/src/value.mkt 'fn filled() -> usize uses alloc {
    let mut v: Vec<u8> = vec_new();
    let reserved = vec_try_reserve(&mut v, 1);
    if !reserved { return 0; }
    vec_push(&mut v, 12);
    v.len()
}

#[test]
fn right() { let x: u8 = 12; assert x == 12; }

#[test]
fn full() uses alloc { let n = filled(); }'
cd memory
run test
json test
run test --alloc-fail-at 1
json test --alloc-fail-at 1
run test --alloc-fail-seed 5
run test --alloc-fail-at 1 --coverage-report ../memory.json
show ../memory.json
run run
run build
cd ..

note 'A program with a dependency'
package leaf leaf word
file leaf/src/word.spec.mkt 'pub fn value() -> u8
    ensures result == 12;

example value() == 12;
example value() != 13;'
file leaf/src/word.mkt 'pub fn value() -> u8 { 12 }'
package app app - leaf=../leaf
file app/src/main.mkt 'fn main() -> u8 { word::value() }'
cd app
run build
status=0
target/debug/app 2> ../out || status=$?
note "the program ended with $status"
run run
run test
run --package ../leaf build
run --package ../leaf run
run --package ../leaf test
