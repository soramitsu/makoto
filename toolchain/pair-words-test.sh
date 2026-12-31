#!/bin/sh
# Each owned vector stores the two words of every initialized row inline.
# Reject all other array widths and check both indices before a read.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-pairs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Inline word pairs failed (%s)\n' "$1" >&2; exit 1; }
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
fn sample(row: usize, column: usize) -> usize uses alloc {
    let mut hits: Vec<[usize; 2]> = vec_new();
    for i in 0usize..4usize {
        let ok = vec_try_reserve(&mut hits, 1);
        if !ok { return 0; }
        vec_push(&mut hits, [i, 0usize]);
    }
    let y = 307usize;
    let n = 812usize;
    let x = 1usize;
    hits[x] = [y, n];
    if hits.len() != 4 { return 0; }
    let first = hits[x][0];
    let second = hits[x][1];
    if first != 307 || second != 812 { return 0; }
    hits[2] = [hits[3][0], hits[1][0]];
    let value = hits[row][column];
    value
}
fn main() uses alloc {
    let a = sample(1, 1);
    let b = sample(2, 0);
    let c = sample(2, 1);
    let d = sample(3, 0);
    assert a == 812 && b == 3 && c == 307 && d == 3;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Vec<\[usize; 2\]>/Vec<[usize; 3]>/'
    reject 's/Vec<\[usize; 2\]>/Vec<[u64; 2]>/'
    reject 's/Vec<\[usize; 2\]>/Vec<[usize]>/'
    reject 's/let mut hits/let hits/'
    reject 's/vec_push(\&mut hits/vec_push(\&hits/'
    reject 's/\[i, 0usize\]/[i]/'
    reject 's/\[i, 0usize\]/[i, i, i]/'
    reject 's/\[i, 0usize\]/[i, true]/'
    reject 's/\[y, n\]/[n]/'
    reject 's/\[y, n\]/[n, n, n]/'
    reject 's/\[y, n\]/[n, 1u64]/'
    reject 's/hits\[x\] =/hits[true] =/'
    reject 's/hits\[x\] =/hits[x] +=/'
    reject 's/let value = hits\[row\]\[column\]/let value = hits[row]/'
    reject 's/let value = hits\[row\]\[column\]/let value = hits[row][false]/'
    reject 's/let value = hits\[row\]\[column\]/let value = hits[true][column]/'
    reject 's/let first =/let first: u32 =/'
    reject 's/let first =/let stale = hits; let first =/'
    trap_bad 's/sample(1, 1)/sample(4, 0)/'
    trap_bad 's/sample(1, 1)/sample(0, 2)/'
    trap_bad 's/hits\[x\] =/hits[4] =/'
done
printf 'Inline word pairs, replacement, bounds and refusal checks passed.\n'
