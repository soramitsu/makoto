#!/bin/sh
# Exercise the original gzip CRC-32 module, its test and its companion.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(dirname "$0")
src="$here/../libraries/flate2/src"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

module() {
    sh "$here/input.sh" "$tmp" flate_crc > "$tmp/input.mkt"
    "$compiler" < "$tmp/input.mkt" > "$tmp/program.c"
}

cp "$here/tests/flate.mkt" "$tmp/main.mkt"
cp "$src/flate_crc.mkt" "$src/flate_crc.spec.mkt" "$tmp/"
module
if [ "$#" = 2 ]; then
    mkdir -p "$tmp/pkg/src"
    cp "$tmp/main.mkt" "$tmp/flate_crc.mkt" "$tmp/flate_crc.spec.mkt" "$tmp/pkg/src/"
    cat > "$tmp/pkg/Kamotsu.toml" <<'TOML'
[package]
name = "flate_test"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
TOML
    "$2" lock "$tmp/pkg" > "$tmp/pin"
    "$2" build-locked "$tmp/pkg" "$tmp/pin" > "$tmp/resolved.c"
    cmp "$tmp/program.c" "$tmp/resolved.c"
fi
run crc32 0
run module-test 0 -DMAKOTO_TEST

# Neither of these inputs indexes the data in the implementation. The
# companion's requires clause must reject them before either can return.
for range in '1, 0' '2, 2'; do
    cat > "$tmp/main.mkt" <<MKT
mod flate_crc;
fn main() { let x: u32 = flate_crc::crc32_update(7, b"x", $range); }
MKT
    module
    run "invalid CRC range $range" 101
done

# The alternate entry point runs every test in order and skips main.
"$compiler" > "$tmp/program.c" <<'MKT'
mod util;
#[test] fn first() uses io { print_str("A"); }
fn main() uses io { print_str("M"); }
#file util
#[test] fn second() uses io { print_str("B"); }
MKT
run normal-main 0
printf M | cmp - "$tmp/out"
run all-tests 0 -DMAKOTO_TEST
printf AB | cmp - "$tmp/out"

body='mod util;
fn main() { assert util::take(2) == 2; }
#file util
pub fn take(n: usize) -> usize { let local: usize = 3; return n; }
#spec util
pub fn take(n: usize) -> usize'
printf '%s\n' "$body requires n > 0 requires n < 3 ensures result == n;" | "$compiler" > "$tmp/program.c"
run two-clauses 0
printf '%s\n' "$body requires n > 0 requires n < 2;" | "$compiler" > "$tmp/program.c"
run second-clause 101
printf '%s\n' "$body requires false;" | "$compiler" > "$tmp/program.c"
run false-clause 101
reject empty "$body requires ;"
reject non-boolean "$body requires n;"
reject local "$body requires n < local;"
reject call "$body requires take(n) == n;"
reject order "$body ensures result == n requires n > 0;"
reject duplicate "$body; pub fn take(n: usize) -> usize requires false;"
reject bad-attribute '#[other] fn f() {} fn main() {}'
reject extra-attribute '#[test] #[test] fn f() {} fn main() {}'
reject attribute-argument '#[test(1)] fn f() {} fn main() {}'
reject entry '#[test] fn main() {}'
reject test-parameter '#[test] fn f(n: u8) {} fn main() {}'
reject test-result '#[test] fn f() -> u8 { return 1; } fn main() {}'
reject test-precondition 'mod util; fn main() {} #file util #[test] fn f() {} #spec util fn f() requires true;'
reject test-body '#[test] fn f() { assert 1; } fn main() {}'
echo 'CRC-32, test entry points and companion preconditions passed'
