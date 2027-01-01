#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-scalar.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Proof model scalar projections failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() {
    let n = check::sample(7);
    assert n == 7;
}
#file check
pub fn sample(n: usize) -> usize { n }
#spec check
struct Record {
    n: usize,
    tags: [u8; 2],
    ok: bool,
}
spec fn entry(n: usize) -> Record {
    Record { n: n, tags: [7u8; 2], ok: n == 7 }
}
spec fn choose(left: bool, a: Record, b: Record) -> Record {
    if left { a } else { b }
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures choose(true, entry(result), entry(8)).ok
    ensures !choose(false, entry(7), entry(8)).ok
    ensures choose(true, entry(n), entry(8)).n == result
    ensures entry(n).n == result;
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/choose(true, entry(result)/choose(false, entry(result)/'
trap_bad 's/!choose(false/!choose(true/'
trap_bad 's/choose(true, entry(n)/choose(false, entry(n)/'
trap_bad 's/entry(n).n == result/entry(n).n != result/'
for change in 's/)).ok/)).missing/' \
    's/)).ok/)).tags/' \
    's/)).ok/)).n/' \
    's/!choose(false/!choose(0/' \
    's/)).ok/)).ok.extra/' \
    's/)).ok/)).ok()/' \
    's/)).ok/)).ok[0]/' \
    's/entry(n).n == result/entry(n).ok == result/' \
    's/usize { n }/usize { entry(n).n }/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Proof model scalar projections passed both modes, 4 traps and 9 refusals."
