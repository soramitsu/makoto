#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-loop-clauses.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Loop clause check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
fn count(unique: usize) -> usize {
    let mut at: usize = 0;
    let mut matched: bool = false;
    while at < unique && !matched
        invariant if matched { at < unique } else { at <= unique }
        decreases unique - at + if matched { 0 } else { 1 }
    {
        if at == 3 { matched = true; continue; }
        at += 1;
    }
    return at;
}
fn main() {
    assert count(5) == 3;
    assert count(2) == 2;
    assert count(0) == 0;
    for j in 0..4
        invariant if j < 4 { j < 5 } else { j == 4 }
    {
        if j == 3 { break; }
    }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/if matched { 0 } else { 1 }/if matched { 1 } else { 1 }/'
trap_bad 's/if matched { 0 } else { 1 }/if matched { 2 } else { 1 }/'
trap_bad 's/if matched { at < unique }/if matched { at > unique }/'
trap_bad 's/if j < 4 { j < 5 }/if j < 4 { j < 3 }/'
reject 's/if matched { 0 } else { 1 }/if matched { true } else { 1 }/'
reject 's/if matched { 0 } else { 1 }/if matched { 0 }/'
reject 's/if matched { 0 } else { 1 }/if 1 { 0 } else { 1 }/'
reject 's/if matched { 0 } else { 1 }/if matched { 0 } else { other }/'
reject 's/if matched { 0 } else { 1 }/if matched { 0 } else { 1 } 2/'
reject 's/if matched { at < unique }/if matched { 1 }/'
reject 's/if j < 4 { j < 5 }/if j < 4 { unknown }/'
reject 's/    return at;/    continue; return at;/'
reject 's/if j == 3 { break; }/j = 2;/'
echo 'Conditional while and range clauses, four runtime traps and nine refusals passed.'
