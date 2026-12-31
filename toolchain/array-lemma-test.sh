#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-lemma.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array lemma check failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() { let ok = check::sample([7u8, 8, 9]); assert ok; }
#file check
pub fn sample(a: [u8; 3]) -> bool {
    proof {
        inspect(Some(a), a);
        inspect(None, a);
    }
    true
}
#spec check
spec fn copy(a: [u8; 3]) -> [u8; 3] { a }
pub fn sample(a: [u8; 3]) -> bool ensures result && copy(a) == a;
#proof check
lemma inspect(r: Option<[u8; 3]>, expected: [u8; 3])
    requires match r { Some(v) => (forall |i in 0..3| v[i] == expected[i]), None => true, }
    ensures copy(expected) == expected
{
    match r {
        Some(v) => {
            assert forall |j in 0..3| v[j] == expected[j];
            assert v == expected;
        },
        None => { assert expected == expected; },
    }
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/assert v == expected/assert v != expected/'
trap_bad 's/assert expected == expected/assert expected != expected/'
trap_bad 's/0\.\.3/0..4/'
trap_bad 's/copy(a) == a/copy(a) != a/'
for change in 's/None => { assert expected/None => { assert v/' \
    's/assert v == expected/assert missing == expected/' \
    's/Some(v) => {/Some(expected) => {/' \
    's/Some(v) => {/Some(v,v) => {/' \
    's/Option<\[u8; 3\]>/Option<[u8; 4]>/' \
    's/assert v == expected/assert v > expected/' \
    's/copy(a) == a/copy(a) < a/' 's/v\[j\]/v[true]/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
done
echo 'Fixed array lemmas passed both arms, four traps and eight refusals.'
