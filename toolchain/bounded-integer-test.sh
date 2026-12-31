#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bounded-integer.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Guarded integer universals failed (%s)\n' "$1" >&2; exit 1; }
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
    let values: [u8; 3] = [2, 3, 4];
    let valid = check::sample(values);
    assert valid;
}
#file check
pub fn sample(values: [u8; 3]) -> bool {
    let mut i: usize = 0;
    while i < 3
        invariant i <= 3
        invariant forall |k: int| 0 <= k < 3 ==> values[k] < 5
        decreases 3 - i
    {
        i += 1;
    }
    true
}
#spec check
pub fn sample(values: [u8; 3]) -> bool
    requires forall |j: int| 0 <= j < 3 ==> values[j] < 5
    ensures forall |k: int| 0 <= k < 3 ==> k - 4 < 0
    ensures forall |z: int| 0 <= z < 0 ==> false
    ensures result;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/values\[k\] < 5/values[k] < 4/'
trap_bad 's/values\[j\] < 5/values[j] < 2/'
trap_bad 's/z < 0/z < 1/'
trap_bad 's/k - 4 < 0/k - 4 < -2/'
trap_bad 's/k < 3 ==> values/k < 4 ==> values/'
for change in 's/0 <= k < 3/-1 <= k < 3/' \
    's/0 <= k < 3/0 < k < 3/' \
    's/0 <= k < 3/0 <= k <= 3/' \
    's/0 <= k < 3/0 <= k < 65536/' \
    's/0 <= k < 3/0 <= k < 18446744073709551616/' \
    's/0 <= k < 3/0 <= j < 3/' \
    's/0 <= k < 3/k < 3/' \
    's/0 <= k < 3/0 <= k < 3 || true/' \
    's/forall |k: int|/exists |k: int|/' \
    's/k: int/k: u8/' \
    's/k < 3 ==>/k < 3 \&\&/' \
    's/0 <= j < 3 ==> values\[j\] < 5/0 <= j < 3 ==> values[j] < 5 <==> true/' \
    's/z < 0 ==> false/z < 0 ==> missing/' \
    's/values\[k\] < 5/values[j] < 5/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Guarded integer universals passed both modes, 5 traps and 14 refusals."
