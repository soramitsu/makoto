#!/bin/sh
# Infer widths from arithmetic in fixed arrays, then retain the emitted
# bytes through vector growth using an independent proof-only sequence.
set -eu
test "$#" -ge 1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-snapshot.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/example" <<'MKT'
fn combine(high: u8, low: u8) -> u8 {
    let bytes = [high * 16 + low, low];
    assert bytes.len() == 2 && bytes[1] == low;
    bytes[0]
}
fn words(x: u16, y: u16) -> u16 {
    let halves = [x + y, x - y];
    halves[0]
}
fn main() uses io, alloc {
    let top = combine(15, 15);
    let middle = combine(10, 11);
    let sum = words(700, 300);
    assert top == 255 && middle == 171 && sum == 1000;
    let mut out: Vec<u8> = vec_new();
    ghost let empty = out@;
    let room = vec_try_reserve(&mut out, 1);
    if !room { return; }
    vec_push(&mut out, combine(2, 10));
    ghost let saved = out@;
    proof { assert out@ == saved; assert saved == out@; assert out@ != empty; }
    let more = vec_try_reserve(&mut out, 1024);
    if !more { return; }
    out[0] = 99;
    proof { assert out@ != saved; assert saved == b"*"; }
}
MKT
fail() { echo "Array or snapshot test failed ($1)" >&2; exit 1; }
alter() {
    sed "$1" "$work/example" > "$work/changed"
    if cmp -s "$work/example" "$work/changed"; then fail "$1 did not change the source"; fi
}
reject() {
    alter "$1"
    rc=0
    "$compiler" < "$work/changed" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" = 1 ] && grep -q '^#error Makoto translation failed' "$work/bad.c" || fail "$1"
}
run() {
    "$compiler" < "$1" > "$work/example.c"
    set -- "$2" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    expected=$1
    shift
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$work/example.c" -o "$work/run"
    rc=0
    "$work/run" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then cat "$work/err" >&2; fail "expected $expected, got $rc"; fi
    if [ "$rc" = 101 ]; then grep -q '^Makoto runtime check failed' "$work/err" || fail trap; fi
}
for compiler do
    run "$work/example" 0
    grep -q 'm_u8 buf_bytes\[\]' "$work/example.c"
    grep -q 'm_u16 buf_halves\[\]' "$work/example.c"
    grep -q 'v_saved = saved_bytes(view(v_out))' "$work/example.c"
    alter 's/ghost let saved =/ghost let saved: Seq<u8> =/'
    run "$work/changed" 0
    alter 's/out@ != saved/out@ == saved/'
    run "$work/changed" 101
    alter 's/let top =/let overflow = combine(16, 15); let top =/'
    run "$work/changed" 101
    reject 's/high \* 16/high * 256/'
    reject 's/high \* 16/high * 16u16/'
    reject 's/+ low, low/+ low, 1u16/'
    reject 's/x + y/x + true/'
    reject 's/ghost let saved = out@/ghost let saved = out/'
    reject 's/ghost let saved = out@/ghost let saved = out@.len()/'
    reject 's/ghost let saved = out@/ghost let saved: Seq<u16> = out@/'
    reject 's/ghost let saved/let saved/'
    reject 's/ghost let saved = out@;/ghost let saved = out@; let leak = saved;/'
    reject 's/ghost let saved = out@;/ghost let saved = out@; print_bytes(saved);/'
    reject 's/out@ == saved/out@ == saved@/'
    reject 's/out@ == saved/out@ == missing/'
    reject 's/out@ == saved/out@ == room/'
done
echo 'Inferred arithmetic array widths and verified independent byte snapshots across growth and mutation.'
