#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-equality.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Fixed field equality failed (%s)\n' "$1" >&2; exit 1; }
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
pub fn sample(n: usize) -> usize {
    proof { assert compares(example_row()); }
    n
}
#spec check
struct Row {
    host: [u64; 4],
    user: [u64; 4],
    other: [u64; 4],
    seen: [bool; 2],
    fresh: [bool; 2],
    names: [usize; 3],
    more: [usize; 3],
}
spec fn example_row() -> Row {
    Row {
        host: [3u64; 4],
        user: [3u64; 4],
        other: [3u64, 3u64, 3u64, 9u64],
        seen: [true; 2],
        fresh: [false; 2],
        names: [7; 3],
        more: [7; 3],
    }
}
spec fn compares(row: Row) -> bool {
    row.user == row.host && row.other != row.host &&
        row.seen != row.fresh && row.names == row.more
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures result == 7;
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/row.user ==/row.user !=/'
trap_bad 's/other !=/other ==/'
trap_bad 's/9u64/3u64/'
trap_bad 's/row.seen !=/row.seen ==/'
trap_bad 's/more: \[7; 3\]/more: [8; 3]/'
for change in 's/row.user ==/row.user </' \
    's/row.seen !=/row.seen >=/' \
    's/row.host/row.unknown/' \
    's/row.host/row.fresh/' \
    's/row.fresh/row.more/' \
    's/row.more/row.host/' \
    's/row.fresh/row.fresh[0]/' \
    's/row.more/row.more.x/' \
    's/host: \[u64; 4\]/host: [u64; 3]/;s/host: \[3u64; 4\]/host: [3u64; 3]/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Fixed field equality passed both modes, 5 traps and 9 refusals."
