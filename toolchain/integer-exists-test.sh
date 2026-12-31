#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-exists.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Guarded integer existentials failed (%s)\n' "$1" >&2; exit 1; }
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
mod search;
fn main() {
    let a: [u8; 4] = [9, 2, 6, 5];
    let found = search::has(a, 5);
    assert found;
    let missing = search::has(a, 7);
    assert !missing;
}

#file search
pub fn has(a: [u8; 4], key: u8) -> bool {
    return a[0] == key || a[1] == key || a[2] == key || a[3] == key;
}

#spec search
pub spec fn width() -> int { 4 }
pub spec fn match_key(a: [u8; 4], key: u8) -> bool {
    exists |x: int| 0 <= x && x < width() && a[x] == key
}
pub spec fn member(n: int, target: int) -> bool {
    exists |k: int| 0 <= k && k < n && k == target
}
pub fn has(a: [u8; 4], key: u8) -> bool
    ensures result <==> match_key(a, key)
    ensures member(1, 0)
    ensures member(7, 6)
    ensures !member(4, 4)
    ensures !member(0, 0)
    ensures !member(-1, 0)
    ensures exists |i: int| 0 <= i && i < 4 && i - 4 == -1;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done

# Check both endpoints, an invalid subscript on the last iteration,
# and two bounds beyond the evaluator's checked work limit.
trap_bad 's/width() -> int { 4 }/width() -> int { 3 }/'
trap_bad 's/width() -> int { 4 }/width() -> int { 5 }/'
trap_bad 's/member(7, 6)/member(7, 7)/'
trap_bad 's/member(1, 0)/member(0, 0)/'
trap_bad 's/member(7, 6)/member(65536, 6)/'
trap_bad 's/member(7, 6)/member(340282366920938463463374607431768211456, 6)/'
for change in \
    's/0 <= x/-1 <= x/' \
    's/0 <= x/0 < x/' \
    's/0 <= x/0 <= unknown/' \
    's/x < width()/x <= width()/' \
    's/x < width()/q < width()/' \
    's/x < width()/x < x/' \
    's/x < width()/x < true/' \
    's/x < width()/x < missing()/' \
    's/x < width()/x < width(x)/' \
    's/a\[x\] == key/a[x] == key || true/' \
    's/a\[x\] == key/a[x] == key ==> false/' \
    's/a\[x\] == key/a[x] == key <==> true/' \
    's/0 <= x && x < width() && //' \
    's/x < width() &&/x < width() ||/' \
    's/exists |x: int|/forall |x: int|/' \
    's/exists |x: int|/exists |x: usize|/'
do
    mutate "$change"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Guarded integer existentials passed both modes, 6 traps and 16 refusals."

