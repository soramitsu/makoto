#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-assert-hint.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'assert-hint check failed (%s)\n' "$1" >&2; exit 1; }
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
    let a = check::valid(3);
    assert a;
}
#file check
pub fn valid(n: u32) -> bool {
    let small = n < 8;
    let large = n > 9;
    if n == 3 {
        assert small && !large by {
            assert n == 3;
            if small { assert n < 8; } else { assert false; }
            assert !large;
        };
    }
    assert n == n by arith;
    small
}
#spec check
pub fn valid(n: u32) -> bool
    ensures result == (n < 8);
example valid(3) admits true;
example valid(12) forbids true;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/small \&\& !large by/small \&\& large by/'
trap_bad 's/assert n == 3;/assert n == 4;/'
trap_bad 's/assert n < 8;/assert n > 8;/'
trap_bad 's/assert !large;/assert large;/'
trap_bad 's/n == n by arith/n != n by arith/'
for change in 's/assert n == 3;/assert missing;/' \
    's/assert n == 3;/assert 3;/' \
    's/assert n == 3;/n = 4;/' \
    's/assert n == 3;/assert n == 3/' \
    's/assert n == 3;/valid(n);/' \
    's/assert n == 3;/unknown(n);/' \
    's/else { assert false; }/else { assert missing; }/' \
    's/if small/if n/' \
    's/by arith/by other/' \
    's/};/} trailing;/' \
    's/!large by/!large by unknown by/' \
    's/!large by/!large by by/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Assertion proof blocks passed both modes, 5 traps and 12 refusals."
