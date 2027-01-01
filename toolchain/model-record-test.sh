#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Nested model record projections failed (%s)\n' "$1" >&2; exit 1; }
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
struct Inner {
    n: usize,
    tags: [u8; 2],
    valid: bool,
}
struct Record { info: Inner, id: usize }
spec fn make(n: usize) -> Record {
    Record { info: Inner { n: n, tags: [7u8; 2], valid: n == 7 }, id: 9 }
}
spec fn good(value: Inner) -> bool {
    value.valid && value.n == 7 && value.tags[0] == 7
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures good(make(n).info)
    ensures !good(make(8).info)
    ensures result == n;
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/good(make(n).info)/!good(make(n).info)/'
trap_bad 's/!good(make(8)/!good(make(7)/'
trap_bad 's/tags\[0\] == 7/tags[0] == 6/'
for change in 's/\.info)/.unknown)/' \
    's/\.info)/.info())/' \
    's/\.info)/.info[0])/' \
    's/\.info)/.id)/' \
    's/\.info)/.info.tags)/' \
    's/good(make(n).info)/good(make(n))/' \
    's/make(n).info/make(false).info/' \
    's/value.tags\[0\]/value.tags[false]/' \
    's/good(make(n).info)/make(n).info/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Nested model record projections passed both modes, 3 traps and 9 refusals."
