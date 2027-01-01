#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-assert-implication.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Assertion implication failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct Height { value: usize }
fn probe(height: Height, hash: [u8; 32], n: u8) {
    assert height.value != 0 ==> (hash[31] & 1) != 0;
    assert (height.value == 99 ==> hash[height.value] == 0);
    assert height.value == 0 ==> n == 0 ==> false;
    assert n == 255 ==> n + 1 > n;
}
fn main() {
    probe(Height { value: 1 }, [1u8; 32], 255);
    probe(Height { value: 0 }, [0u8; 32], 1);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/height.value != 0 ==>/height.value ==>/' \
        's/==> (hash\[31\] \& 1) != 0;/==> hash[31];/' \
        's/==> n == 0/==> missing == 0/' \
        's/assert n == 255/let bad = n == 255/' \
        's/assert n == 255 ==> n + 1 > n;/if n == 255 ==> true { return; }/' \
        's/assert n == 255 ==> n + 1 > n;/assert true ==> ;/' \
        's/assert n == 255 ==> n + 1 > n;/assert false ==> print_uint(0);/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
trap_bad 's/\[1u8; 32\]/[2u8; 32]/'
trap_bad 's/n == 0 ==> false/n == 1 ==> false/'
trap_bad 's/n + 1 > n/n + 1 < n/'
echo "Implications in assertions passed both modes, three traps and seven refusals per mode."
