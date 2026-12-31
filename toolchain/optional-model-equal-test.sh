#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-model-equal.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Captured arrays compared with models failed (%s)\n' "$1" >&2; exit 1; }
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
    let first = check::select(9, true);
    let next = check::select(4, false);
}
#file check
pub fn select(b: u8, keep: bool) -> Option<[u8; 2]> {
    if !keep { return None; }
    Some([b; 2])
}
#spec check
spec fn fill(b: u8) -> [u8; 2] { [b; 2] }
pub fn select(b: u8, keep: bool) -> Option<[u8; 2]>
    ensures match result {
        Some(bytes) => keep && bytes == fill(b),
        None => !keep,
    };
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/bytes ==/bytes !=/'
trap_bad 's/fill(b),/fill(3),/'
trap_bad 's/None => !keep/None => keep/'
for change in 's/\[u8; 2\] { \[b; 2\] }/[u8; 3] { [b; 3] }/' \
    's/\[u8; 2\] { \[b; 2\] }/[u64; 2] { [0u64; 2] }/' \
    's/bytes ==/bytes </' \
    's/bytes ==/bytes[0] ==/' \
    's/bytes ==/unknown ==/' \
    's/fill(b),/fill(false),/' \
    's/Some(bytes)/Some(_)/' \
    's/None => !keep/None => bytes == fill(b)/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Captured arrays compared with models passed both modes, 3 traps and 8 refusals."
