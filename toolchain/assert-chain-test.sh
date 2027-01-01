#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-assert-chain.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Comparison chains in assertions failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() {
    let x: usize = 1;
    assert 0 <= x <= 2;
    assert 0 < x < 3;
    assert 0 < x <= x < 2;
    let count = 56u32;
    assert 1 <= count <= 128;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/0 <= x <= 2/0 <= x < 1/'
trap_bad 's/0 < x < 3/1 < x < 3/'
trap_bad 's/1 <= count <= 128/1 <= count <= 55/'
for change in 's/0 <= x <= 2/0 <= x <= true/' \
    's/0 <= x <= 2/false <= x <= 2/' \
    's/0 <= x <= 2/0 <= missing <= 2/' \
    's/0 <= x <= 2/0 <= x <=/' \
    's/0 <= x <= 2/0 <= x <= false < 3/' \
    's/assert 0 <= x <= 2;/let chain = 0 <= x <= 2;/' \
    's/assert 0 <= x <= 2;/if 0 <= x <= 2 { return; }/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Comparison chains in assertions passed both modes, 3 traps and 7 refusals."
