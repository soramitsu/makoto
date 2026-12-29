#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-tail.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Match tail failed (%s)\n' "$1" >&2; exit 1; }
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
mod checks;
fn pick(n: usize) -> Option<usize> {
    if n == 0 { return None; }
    Some(n)
}
fn store(out: &mut Vec<u8>, byte: u8) -> bool uses alloc {
    if !vec_try_reserve(&mut out, 1) { return false; }
    vec_push(&mut out, byte);
    true
}
fn evaluate(n: usize) -> Option<usize> uses alloc {
    let selected = pick(n);
    let mut out: Vec<u8> = vec_new();
    let ok = match selected {
        Some(p) => {
            let stop = p + 1;
            if stop > 8 { return None; }
            store(&mut out, stop as u8)
        },
        None => store(&mut out, 0u8),
    };
    if !ok || out.len() != 1 { return None; }
    let valid = match selected {
        Some(p) => {
            let value = out[0];
            if p > 7 { return None; }
            checks::same(value, p + 1)
        },
        None => { false },
    };
    if !valid { return Some(20); }
    Some(out[0] as usize)
}
fn test(n: usize) -> usize uses alloc {
    let answer = match evaluate(n) { Some(value) => value, None => 99usize, };
    answer
}
fn main() uses alloc {
    assert test(0) == 20;
    assert test(4) == 5;
    assert test(7) == 8;
    assert test(8) == 99;
}
#file checks
pub fn same(value: u8, n: usize) -> bool {
    value as usize == n
}
#spec checks
pub fn same(value: u8, n: usize) -> bool;
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/None => store(\&mut out, 0u8)/None => 7usize/'
    reject 's/None => { false }/None => { 0usize }/'
    reject 's/store(\&mut out, stop as u8)/store(\&out, stop as u8)/'
    reject 's/checks::same(value, p + 1)/checks::same(value, true)/'
    reject 's/checks::same(value, p + 1)/unknown::same(value, p + 1)/'
    reject 's/pub fn same/fn same/'
    reject 's/let valid = match/let valid: usize = match/'
    reject 's/let ok = match/let ok: usize = match/'
    reject 's/let stop = p + 1;/let stop = true;/'
    reject 's/if stop > 8 { return None; }/if stop > 8 { return true; }/'
    reject 's/checks::same(value, p + 1)/checks::same(value, p + 1);/'
    trap_bad 's/if stop > 8/if stop > 7/'
done
printf 'Match block tail calls, guard returns and arm type refusals passed.\n'
