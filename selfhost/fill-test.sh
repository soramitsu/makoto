#!/bin/sh
# Run the original fill program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${FILL_SRC:-"$here/../examples/fill/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fill.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

sh "$here/input.sh" "$src" buffer > "$tmp/input"
printf '0 7 7 7 \n0 7 7 7 \n3 3 7 7 \n' > "$tmp/expected"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run fill 0
    cmp "$tmp/expected" "$tmp/out"
    run fill-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]
done

mutate() {
    sed "$2" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/input"; then exit 1; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    run "$1" 101
}

# The first two edits violate opposite ends of the precondition. A wrong
# assignment breaks the filled prefix. A write before the loop tests
# whether old(a) refers to function entry instead of the first iteration.
mutate reversed 's/, 1, 4, 7);/, 3, 2, 7);/'
mutate too-long 's/, 1, 4, 7);/, 1, 5, 7);/'
mutate prefix 's/a\[i\] = v;/a[i] = v + 1;/'
mutate before-loop 's/let mut i = lo;/a[0] = v; let mut i = lo;/'
mutate fill-post 's/| a\[i\] == v/| a[i] != v/'
mutate outside-post 's/a\[i\] == old(a)\[i\]/a[i] != old(a)[i]/'

# Check slice offsets, a nested exclusive reborrow, maximum element
# width, a zero-sized array, and early returns with live snapshots.
"$checked" > "$tmp/program.c" <<'MKT'
fn touch(a: &mut [u32])
    ensures forall |k in 0..a.len()| k > 0 ==> a[k] == old(a)[k]
{
    if a.len() == 0 { return; }
    a[0] = u32::MAX;
    while false
        invariant forall |k in 1..a.len()| a[k] == old(a)[k]
        decreases a.len()
    {}
    return;
}
fn relay(a: &mut [u32]) requires 0 < 1 <= 2 <= a.len() {
    touch(&mut a[1..2]);
}
fn read(a: &[u32]) -> u32
    requires a.len() > 0
    ensures result == old(a)[0]
    ensures forall |k in 0..a.len()| a[k] == old(a)[k]
{ a[0] }
fn main() {
    let mut empty: [u32; 0] = [0u32; 0];
    touch(&mut empty);
    let mut a: [u32; 3] = [3, 4u32, 5];
    relay(&mut a);
    assert a[0] == 3 && read(&a[1..3]) == u32::MAX && a[2] == 5;
}
MKT
run reborrow 0

# The second disjunct would otherwise admit this precondition. Even
# after 1 < 0 failed, a comparison chain must evaluate every operand.
"$checked" > "$tmp/program.c" <<'MKT'
fn strict(a: &[u32]) requires 1 < 0 < a[0] || true {}
fn main() { let x: [u32; 0] = [0; 0]; strict(&x); }
MKT
run strict-chain 101

for body in 'a[1] = 0;' 'let x: u32 = a[1];' 'pass(&mut a[0..2]);' 'pass(&mut a[1..0]);'; do
    printf 'fn pass(x: &mut [u32]) {} fn main() { let mut a: [u32; 1] = [1]; %s }\n' "$body" | "$seed" > "$tmp/program.c"
    run "$body" 101
done

reject shared-write 'fn f(a: &[u32]) { a[0] = 1; } fn main() {}'
reject alias 'fn f(a: &mut [u32], b: &[u32]) {} fn main() { let mut x: [u32; 2] = [1,2]; f(&mut x[0..1], &x); }'
reject immutable 'fn f(a: &mut [u32]) {} fn main() { let x: [u32; 1] = [1]; f(&mut x); }'
reject widen 'fn f(a: &mut [u32]) {} fn main() { let mut x: [u8; 1] = [1]; f(&mut x); }'
reject wrong-value 'fn f(a: &mut [u32]) { a[0] = 1u64; } fn main() {}'
reject too-large 'fn main() { let x: [u32; 1] = [4294967296]; }'
reject wrong-size 'fn main() { let x: [u32; 2] = [1]; }'
reject wrong-repeat 'fn main() { let x: [u32; 1] = [0u8; 1]; }'
reject old-in-body 'fn f(a: &mut [u32]) { let x: u32 = old(a)[0]; } fn main() {}'
reject old-in-pre 'fn f(a: &mut [u32]) requires old(a)[0] == 0 {} fn main() {}'
reject unbounded 'fn main() ensures forall |k: usize| true {}'
reject malformed 'fn main() ensures forall |k in 0..1 true {}'
reject shadow 'fn f(k: usize) ensures forall |k in 0..1| true {} fn main() {}'
reject escaped 'fn main() ensures forall |k in 0..1| true ensures k == 0 {}'
reject non-boolean 'fn main() ensures forall |k in 0..1| k {}'
reject bad-bound 'fn main() ensures forall |k in false..1| true {}'
reject impure 'fn f() -> bool { true } fn main() { while false invariant forall |k in 0..1| f() {} }'
for tool in "$seed" "$checked"; do
    echo 'fn main() { let x: usize = 1; assert 0 <= x <= 2; }' | "$tool" > "$tmp/program.c"
    run assert-chain 0
    echo 'fn main() { let x: usize = 3; assert 0 <= x <= 2; }' | "$tool" > "$tmp/program.c"
    run false-chain 101
done
reject exec-chain 'fn main() { let x: usize = 1; let valid = 0 <= x <= 2; }'
reject guard-chain 'fn main() { let x: usize = 1; if 0 <= x <= 2 { return; } }'
reject assert-chain-type 'fn main() { let x: usize = 1; assert 0 <= x <= true; }'
reject chain-type 'fn f(x: usize) requires 0 <= x <= true {} fn main() {}'
echo 'Fill, u32 slice loans, comparison chains and quantified contracts passed'
