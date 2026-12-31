#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-projected-model.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array projection check failed (%s)\n' "$1" >&2; exit 1; }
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
mod api;
fn main() { let ok = api::valid(9); assert ok; }
#file api
pub fn valid(x: u8) -> bool { true }
#spec api
#[derive(Copy)]
struct Group { digits: [u8; 3], carry: u8 }
#[derive(Copy)]
struct View { prefix: [u8; 3], total: u8 }
spec fn group(x: u8) -> Group {
    Group { digits: [x, 7, 3], carry: 2 }
}
spec fn view(x: u8) -> View {
    View { prefix: group(x).digits, total: group(x).carry }
}
pub fn valid(x: u8) -> bool
    ensures result && view(x).total == 2
    ensures forall |j in 0..3| view(x).prefix[j] == group(x).digits[j]
    ensures group(x).digits[0] == x && 7 == view(x).prefix[1];
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/== 2$/== 3/'
trap_bad 's/digits\[0\]/digits[3]/'
trap_bad 's/0\.\.3/0..4/'
trap_bad 's/7 == view/5 == view/'
for change in 's/prefix: \[u8; 3\]/prefix: [u8; 2]/' \
    's/prefix: \[u8; 3\]/prefix: [u32; 3]/' \
    's/prefix: group(x).digits/prefix: group(x).carry/' \
    's/prefix: group(x).digits/prefix: group(x).missing/' \
    's/prefix: group(x)/prefix: group(true)/' \
    's/digits\[j\]/digits[true]/' 's/digits\[j\]/digits[]/' \
    's/digits\[j\]/other[j]/' 's/digits\[j\]/digits[j][0]/' \
    's/digits\[j\]/digits[j, j]/' 's/digits\[j\]/carry[j]/' \
    's/group(x).digits\[0\]/group(unknown).digits[0]/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
done
echo 'Fixed model projections passed with four traps and 12 refusals.'
