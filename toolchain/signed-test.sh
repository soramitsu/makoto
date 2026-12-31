#!/bin/sh
# Compile a framed module stream with the candidate and check both typing
# and runtime behavior. Optionally exercise lock resolution with a driver.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualified.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'TOML'
[package]
name = "signed_calls"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
TOML
cat > "$tmp/src/main.mkt" <<'MKT'
mod talk;
fn main() uses io {
    let x: i64 = 12;
    let y: i64 = 2;
    let minimum: i64 = -9223372036854775808;
    assert minimum == -0x8000000000000000;
    assert x * -2 == -24 && x / -y == -6;
    assert x + -y == 10 && x - -y == 14;
    assert x % -5 == 2 && (x + y) - x == y;
    assert x - y * -2 == 16 && x - y - 1 == 9;
    talk::say(minimum);
    talk::say(x * -2);
}
MKT
cat > "$tmp/src/talk.mkt" <<'MKT'
pub fn say(n: i64) uses io { print_int(n); println(); }
MKT
{
    cat "$tmp/src/main.mkt"
    printf '\n#file talk\n'
    cat "$tmp/src/talk.mkt"
} > "$tmp/input"
if [ "$#" = 2 ]; then
    "$2" lock "$tmp" > "$tmp/pin"
    "$2" locked "$tmp" "$tmp/pin" > "$tmp/resolved"
    cmp "$tmp/input" "$tmp/resolved"
fi
"$compiler" < "$tmp/input" > "$tmp/test.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
"$tmp/test" > "$tmp/output"
printf '%s\n' '-9223372036854775808' '-24' | cmp - "$tmp/output"

reject() {
    status=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/rejected.c" 2> "$tmp/error" || status=$?
    if [ "$status" != 1 ]; then
        echo "Expected $1 to be refused, got status $status" >&2
        exit 1
    fi
}
reject below-minimum 'fn main() { let x: i64 = -9223372036854775809; }'
reject above-maximum 'fn main() { let x: i64 = 9223372036854775808; }'
reject unsigned-suffix 'fn main() { let x: i64 = -9223372036854775808u64; }'
reject unsigned-context 'fn main() { let x: u64 = -9223372036854775808; }'
reject wrong-module 'mod talk; fn main() { other::say(); }
#file talk
pub fn say() {}'
reject private-call 'mod talk; fn main() { talk::say(); }
#file talk
fn say() {}'
reject missing-effect 'mod talk; fn main() { talk::say(); }
#file talk
pub fn say() uses io { println(); }'

# Negation of a value at the signed minimum still overflows at runtime.
printf '%s\n' 'fn main() { let x: i64 = -9223372036854775808; let y: i64 = -x; }' | "$compiler" > "$tmp/neg.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/neg.c" -o "$tmp/neg"
status=0
"$tmp/neg" 2> "$tmp/error" || status=$?
[ "$status" -eq 101 ]
echo 'Qualified calls and signed expression tests passed'
