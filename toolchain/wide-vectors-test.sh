#!/bin/sh
# Keep all 128 bits in the owned vector, through reborrows and on
# return. Checked examples must accept the same literals as code.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Wide vector failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
cat > "$tmp/source" <<'MKT'
fn read(xs: &[u128], n: usize) -> u128 {
    let value = xs[n];
    value
}
fn forward(xs: &[u128]) -> u128 {
    read(&xs, 1)
}
fn make(n: usize) -> Option<Vec<u128>> uses alloc {
    let mut tmp: Vec<u128> = vec_new();
    if !vec_try_reserve(&mut tmp, 2) { return None; }
    vec_push(&mut tmp, 18446744073709551617u128);
    vec_push(&mut tmp, 0u128);
    tmp[1] = u128::MAX;
    if n == 0 { return Some(vec_new()); }
    if n > 1 { return None; }
    Some(tmp)
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let values = make(n)?;
    if values.len() == 0 { return Some(0); }
    let t = forward(&values);
    if t != u128::MAX { return None; }
    if values[0] != 18446744073709551617u128 { return None; }
    Some(values.len())
}
fn main() uses alloc {
    let empty = match verify(0) { Some(n) => n == 0, None => false, };
    let one = match verify(1) { Some(n) => n == 2, None => false, };
    let none = match verify(2) { Some(n) => false, None => true, };
    assert empty && one && none;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Option<Vec<u128>>/Option<Vec<u64>>/'
    reject 's/Vec<u128> =/Vec<u64> =/'
    reject 's/\&\[u128\]/\&[u64]/'
    reject 's/\&\[u128\]/\&mut [u128]/'
    reject 's/let value =/let value: u64 =/'
    reject 's/let value =/xs[n] = 0u128; let value =/'
    reject 's/vec_push(\&mut tmp, 0u128)/vec_push(\&mut tmp, 0u64)/'
    reject 's/vec_push(\&mut tmp, 0u128)/vec_push(\&tmp, 0u128)/'
    reject 's/tmp\[1\] = u128::MAX/tmp[1] = u64::MAX/'
    reject 's/let values =/let values: Vec<u64> =/'
    reject 's/let t =/let stale = values; let t =/'
    reject 's/forward(\&values)/forward(\&mut values)/'
    trap_bad 's/read(\&xs, 1)/read(\&xs, 2)/'
    trap_bad 's/tmp\[1\] =/tmp[2] =/'
    trap_bad 's/let t = forward(\&values);/let t = forward(\&values) + 1u128;/'
done
cat > "$tmp/source" <<'MKT'
mod weights;
fn main() {}
#file weights
pub fn copy(xs: &[u128]) -> Option<Vec<u128>> {
    let mut out: Vec<u128> = vec_new();
    for i in 0usize..xs.len() {
        if !vec_try_reserve(&mut out, 1) { return None; }
        vec_push(&mut out, xs[i]);
    }
    Some(out)
}
#spec weights
pub fn copy(xs: &[u128]) -> Option<Vec<u128>>
    uses alloc
    ensures match result { Some(rows) => rows.len() == xs.len(), None => xs.len() > 0, };
example copy([0, u128::MAX]) admits Some([0, u128::MAX]);
example copy([1]) forbids Some([]);
example copy([]) admits Some([]);
example copy([]) forbids None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[0, u128::MAX\]/[true, true]/'
reject 's/\[0, u128::MAX\]/[u64::MAX]/'
reject 's/\[0, u128::MAX\]/[unknown]/'
mutate 's/forbids Some(\[\])/admits Some([])/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Wide vector propagation, bounds, overflow, proposal and refusal checks passed.\n'

