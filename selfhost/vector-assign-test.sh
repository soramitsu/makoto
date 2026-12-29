#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vector-assign.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned vector assignment failed (%s)\n' "$1" >&2; exit 1; }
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
fn row(n: usize) -> Option<Vec<usize>> uses alloc {
    let mut values: Vec<usize> = vec_new();
    if !vec_try_reserve(&mut values, 1) { return None; }
    vec_push(&mut values, n + 1);
    Some(values)
}
fn steps(n: usize) -> Option<usize> uses alloc {
    let mut previous: Vec<usize> = vec_new();
    for i in 0usize..n {
        let cells = row(i)?;
        if i > 0 && (previous.len() != 1 || previous[0] != i) { return None; }
        if i >= 3 || cells.len() != 1 { return None; }
        previous = cells;
    }
    if previous.len() == 0 { return Some(0); }
    Some(previous[0])
}
fn words() -> u64 uses alloc {
    let mut dest: Vec<u64> = vec_new();
    let mut src: Vec<u64> = vec_new();
    if !vec_try_reserve(&mut dest, 1) { return 0u64; }
    if !vec_try_reserve(&mut src, 1) { return 0u64; }
    vec_push(&mut dest, 1u64);
    vec_push(&mut src, 17u64);
    dest = src;
    dest[0]
}
fn run(n: usize) -> usize uses alloc {
    let answer = match steps(n) { Some(value) => value, None => 99usize, };
    answer
}
fn main() uses alloc {
    assert run(0) == 0;
    assert run(1) == 1;
    assert run(3) == 3;
    assert run(4) == 99;
    assert words() == 17u64;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/previous = cells;/previous = previous;/'
    reject 's/previous = cells;/previous = cells; let stale = cells.len();/'
    reject 's/previous = cells;/previous = cells; previous = cells;/'
    reject 's/previous = cells;/for j in 0usize..2usize { previous = cells; }/'
    reject 's/for i in 0usize/let external = row(n)?; for i in 0usize/; s/previous = cells;/previous = external;/'
    reject 's/let mut previous/let previous/'
    reject 's/previous = cells;/previous = \&cells;/'
    reject 's/previous = cells;/previous = cells[0];/'
    reject 's/previous = cells;/previous += cells;/'
    reject 's/dest = src;/dest = src; let stale = src.len();/'
    reject 's/dest = src;/dest = dest;/'
    reject 's/src: Vec<u64>/src: Vec<usize>/; s/src, 17u64/src, 17usize/'
    trap_bad 's/assert words() == 17u64/assert words() == 1u64/'
done
printf 'Local word-vector assignment, loop cleanup and move refusals passed.\n'
