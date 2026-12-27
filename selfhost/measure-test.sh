#!/bin/sh
# Loop variants use integer arithmetic in a pure context. A payload
# observer is valid only on its own variant, even in a postcondition.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-measures.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Measure or result observer regression ($1)" >&2; exit 1; }
run() {
    "$compiler" < "$tmp/input" > "$tmp/test.c" || fail "$1"
    "${CC:-cc}" -std=c11 -Werror=return-type -O1 "$tmp/test.c" -o "$tmp/test"
    rc=0
    "$tmp/test" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = "$2" ] || fail "$1 exited $rc"
}
reject() {
    rc=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] && [ -s "$tmp/error" ] || fail "$1"
}
cat > "$tmp/program" <<'MKT'
fn observe(b: bool) -> Result<usize, i64>
    ensures is_ok(result) ==> unwrap_spec(result) == 17
    ensures is_err(result) ==> err_spec(result) == -7i64
{
    if b { return Ok(17); }
    return Err(-7i64);
}
fn main() {
    let yes: Result<usize, i64> = observe(true);
    let no: Result<usize, i64> = observe(false);
    assert yes == Ok(17) && no == Err(-7i64);
    let mut at_byte: usize = 0;
    let mut bits: u32 = 3;
    while at_byte < 3 decreases 8 * (3 - at_byte) + bits {
        if bits == 0 { bits = 7; at_byte += 1; }
        else { bits -= 1; }
    }
    assert at_byte == 3 && bits == 7;
}
MKT
for compiler in "$@"; do
    cp "$tmp/program" "$tmp/input"
    run guarded 0
    sed 's/is_ok(result) ==>/is_err(result) ==>/' "$tmp/program" > "$tmp/input"
    run wrong-success 101
    sed 's/is_err(result) ==>/is_ok(result) ==>/' "$tmp/program" > "$tmp/input"
    run wrong-error 101
    sed 's/8 \* (3 - at_byte) + bits/3 - at_byte/' "$tmp/program" > "$tmp/input"
    run stationary 101
    sed 's/8 \* (3 - at_byte) + bits/at_byte - 1/' "$tmp/program" > "$tmp/input"
    run negative 101
    reject tag 'fn f() -> u8 ensures unwrap_spec(result) == 0 { return 0; } fn main() {}'
    reject arity 'fn f() -> Result<u8, u8> ensures err_spec(result, result) == 0 { return Ok(0); } fn main() {}'
    reject executable 'fn f(r: Result<u8, u8>) -> u8 { return unwrap_spec(r); } fn main() {}'
    reject boolean 'fn main() { while false decreases true {} }'
    reject effect 'fn read() -> usize uses io { return 1; } fn main() uses io { while false decreases read() {} }'
done
echo 'Guarded result observers and mixed-width measures passed, including four traps and five refusals.'
