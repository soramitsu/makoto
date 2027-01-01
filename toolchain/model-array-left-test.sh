#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-array-left.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Comparing fields of inline model results failed (%s)\n' "$1" >&2; exit 1; }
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
    let ok = check::sample(7);
    assert ok;
}
#file check
pub fn sample(n: u8) -> bool {
    let mut bytes = [7u8; 2];
    assert make(n).path == bytes;
    bytes[0] = 6;
    assert make(n).path != bytes;
    true
}
#spec check
struct Frame { path: [u8; 2], id: usize }
spec fn make(n: u8) -> Frame {
    Frame { path: [n; 2], id: 4 }
}
pub fn sample(n: u8) -> bool requires n == 7 ensures result;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/make(n).path ==/make(n).path !=/'
trap_bad 's/make(n).path !=/make(n).path ==/'
trap_bad 's/bytes\[0\] = 6/bytes[0] = 7/'
for change in 's/\[7u8; 2\]/[7u8; 3]/' \
    's/\[7u8; 2\]/[7u16; 2]/' \
    's/make(n).path/make(n).bad/' \
    's/make(n).path/make(n).id/' \
    's/make(n).path/make(n).path[0]/' \
    's/make(n).path ==/make(n).path </' \
    's/make(n).path/make(false).path/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Comparing fields of inline model results passed both modes, 3 traps and 7 refusals."
