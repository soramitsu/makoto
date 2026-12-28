#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-foreign-model.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Qualified model dependency checks failed (%s)\n' "$1" >&2; exit 1; }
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
mod local;
mod other;
fn main() {
    let n = local::read(7);
    assert n == 7;
}
#file local
pub fn read(n: usize) -> usize { n }
#file other
pub fn id(n: usize) -> usize { n }
#spec local
spec fn called(n: usize) -> usize { other::initial(n) }
spec fn initial(n: usize) -> usize { called(n) }
pub fn read(n: usize) -> usize
    requires n == 7
    ensures result == initial(n)
    ensures result == 7;
example read(7) admits 7;
example read(7) forbids 0;
#spec other
pub spec fn initial(n: usize) -> usize { n }
pub fn id(n: usize) -> usize ensures result == n;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/result == initial(n)/result != initial(n)/'
trap_bad 's/other::initial(n)/other::initial(8)/'
for change in 's/other::initial(n)/local::initial(n)/' \
    's/other::initial(n)/initial(n)/' \
    's/other::initial(n)/other::oops(n)/' \
    's/other::initial(n)/missing::initial(n)/' \
    's/other::initial(n)/other::initial(true)/' \
    's/pub spec fn initial/spec fn initial/' \
    's/other::initial(n)/local::called(n)/' \
    's/pub spec fn initial(n: usize) -> usize { n }/pub spec fn initial(n: usize) -> usize { local::called(n) }/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -Eq "unsupported or invalid|cyclic, invalid or oversized module graph" "$work/error" || fail "diagnostic $change"
done
echo "Qualified model dependency checks passed both modes, 2 traps and 8 refusals."
