#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-grouped-array.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Parenthesized array branches failed (%s)\n' "$1" >&2; exit 1; }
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
spec fn pair(a: u8) -> [u8; 2] { [a, 9u8] }
spec fn valid(a: [u8; 2], x: u8) -> bool {
    a[0] == x && a[1] == 9
}
pub fn sample(n: usize) -> usize
    requires n == 7
    ensures result == n
    ensures valid((if n == 7 { pair(1) } else { pair(2) }), 1)
    ensures valid((if n == 8 { pair(1) } else { pair(2) }), 2);
example sample(7) admits 7;
example sample(7) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/}), 1)/}), 2)/'
trap_bad 's/}), 2)/}), 1)/'
trap_bad 's/\[a, 9u8\]/[a, 8u8]/'
for change in 's/pair(1)/[1u8; 3]/' \
    's/pair(2)/[2u8; 3]/' \
    's/pair(2)/[2u32; 2]/' \
    's/pair(1)/true/' \
    's/pair(2)/missing/' \
    's/if n == 7/if n/' \
    's/else { pair(2) }/else { pair(false) }/' \
    's/pair(2) }/pair(2) }, 8/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Parenthesized array branches passed both modes, 3 traps and 8 refusals."
