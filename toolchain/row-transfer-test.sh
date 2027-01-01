#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-transfer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Loop row transfer failed (%s)\n' "$1" >&2; exit 1; }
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
cat > "$tmp/source" <<'MKT'
struct Row { next: usize, end: bool }
struct Other { next: usize, end: bool }
fn read(n: usize) -> Option<Row> {
    if n > 2 { return None; }
    Some(Row { next: n + 1, end: false })
}
fn rows(n: usize) -> Option<Vec<Row>> uses alloc {
    let mut out: Vec<Row> = vec_new();
    let mut i = 0usize;
    while i < n
        decreases n - i
    {
        let entry = read(i)?;
        let room = vec_try_reserve(&mut out, 1);
        if !room { return None; }
        i = entry.next;
        vec_push(&mut out, entry);
    }
    Some(out)
}
fn offsets(n: usize) -> Option<Vec<usize>> uses alloc {
    if n == 2 { return None; }
    let mut out: Vec<usize> = vec_new();
    if !vec_try_reserve(&mut out, 1) { return None; }
    vec_push(&mut out, n);
    Some(out)
}
fn finish(n: usize, ok: bool) -> Option<usize> {
    if !ok { return None; }
    Some(n + 7)
}
fn combine(n: usize, ok: bool) -> Option<usize> uses alloc {
    let entries = rows(n)?;
    let steps = offsets(entries.len())?;
    let mut answer = steps[0];
    answer = finish(answer, ok)?;
    Some(answer)
}
fn run(n: usize, ok: bool) -> usize uses alloc {
    let got = combine(n, ok);
    match got { Some(x) => x, None => 0usize, }
}
fn main() uses alloc {
    assert run(0, true) == 7;
    assert run(1, true) == 8;
    assert run(2, true) == 0;
    assert run(3, true) == 10;
    assert run(4, true) == 0;
    assert run(3, false) == 0;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/vec_push(.*entry);/& let moved = entry.next;/'
    reject 's/vec_push(.*entry);/& &/'
    reject 's/let entry = read(i)?;/let entry = read(i)?; while i < n decreases n - i {/; s/vec_push(.*entry);/& }/'
    reject 's/let entry = read(i)?;//; s/while i < n/let entry = read(i)?; while i < n/'
    reject 's/entry = read(i)/entry: Other = read(i)/'
    reject 's/let steps =/let steps: Vec<u64> =/'
    reject 's/let steps = offsets(entries.len())?;/let saved: Option<Vec<usize>> = offsets(entries.len()); let steps = saved?;/'
    reject 's/let mut answer/let answer/'
    reject 's/answer = finish/answer += finish/'
    reject 's/answer = finish(answer, ok)/answer = read(answer)/'
    reject 's/fn combine(n: usize, ok: bool) -> Option<usize> uses alloc/fn combine(n: usize, ok: bool) -> Option<usize>/'
    mutate 's/assert run(3, true) == 10/assert run(3, true) == 9/'
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for false runtime assertion"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'runtime diagnostic'
done
printf 'Loop row transfers, optional vectors, scalar assignment and refusal checks passed.\n'
