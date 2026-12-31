#!/bin/sh
# Preserve unsigned big integer values across owning arrays, borrows and snapshots.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-unsigned-array.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::word;
fn main() {
    let mut a = word(123);
    assert a.len() == 4 && a[0] == 123BigUint && a[3] == a[0];
    let before = a;
    let filled = rows::copy(&mut a, &before);
    assert filled && before[1] == a[0] && a[1] == 123BigUint;
    let mut short: [BigUint;1] = [4BigUint;1];
    let unchanged = rows::copy(&mut short, &before);
    assert !unchanged && short[0] == 4BigUint;
    let huge = a[0];
    assert huge >> 255 == 1BigUint;
    let copied = rows::read(&a);
    let pair = rows::pick(3);
    assert pair == Some([3BigUint, 3BigUint]);
    let none = rows::pick(0);
    assert none == None;
    assert copied == huge;
}
#file rows
pub fn word(n: u64) -> [BigUint;4] {
    let mut a = [0 as BigUint;4];
    a[0] = n as BigUint;
    a[1] = 1BigUint << 255;
    a[2] = a[1] ^ a[0];
    a[3] = a[2] ^ a[1];
    a
}
pub fn copy(dst: &mut [BigUint], src: &[BigUint]) -> bool {
    if dst.len() < 2 || src.len() < 2 { return false; }
    dst[0] = src[1];
    dst[1] = src[0];
    true
}
pub fn read(a: &[BigUint]) -> BigUint {
    a[0]
}
pub fn pick(n: u64) -> Option<[BigUint;2]> {
    if n == 0 { return None; }
    Some([n as BigUint;2])
}
#spec rows
pub fn word(n: u64) -> [BigUint;4]
    ensures result[0] == n as BigUint && result[3] == result[0];
pub fn copy(dst: &mut [BigUint], src: &[BigUint]) -> bool
    ensures result ==> dst.len() >= 2 && dst[0] == src[1] && dst[1] == src[0]
    ensures !result ==> dst@ == old(dst)@;
pub fn read(a: &[BigUint]) -> BigUint ensures result == a[0];
pub fn pick(n: u64) -> Option<[BigUint;2]>
    ensures match result {
        Some(p) => p[0] == n as BigUint && p[0] == p[1] && n != 0,
        None => n == 0,
    };
example pick(0) admits None;
example pick(3) admits Some([3BigUint;2]);
example pick(4) forbids Some([3,4]);
example copy([0,0] => [3,2],[2,3]) admits true;
example copy([5] => [5],[2,3]) admits false;
example copy([5] => [6],[2,3]) forbids false;
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    action=${2:-main}
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "$action" = proposals ]; then set -- "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES; fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/\[0 as BigUint;4\]/[0 as BigInt;4]/' \
        's/\[0 as BigUint;4\]/[0 as BigUint;3]/' \
        's/\[0 as BigUint;4\]/[0 as BigUint;4,5]/' \
        's/\[0 as BigUint;4\]/[0 as BigUint;65536]/' \
        's/let before =/let before: [BigUint;3] =/' \
        's/let before =/let before: [BigInt;4] =/' \
        's/let mut a = word/let a = word/' \
        's/let mut a = \[/let a = [/' \
        's/1BigUint << 255/1BigInt << 255/' \
        's/1BigUint << 255/false/' \
        's/1BigUint << 255/-1/' \
        's/1BigUint << 255/1u64/' \
        's/1BigUint << 255/1BigUint << true/' \
        's/a\[1\] =/a[true] =/' \
        's/\&mut a, \&before/\&mut a, \&a/' \
        's/\&mut a, \&before/\&a, \&before/' \
        's/\&mut a, \&before/\&mut a, \&mut before/' \
        's/dst\[0\] = src\[1\]/src[0] = dst[1]/' \
        's/dst\[0\] = src\[1\]/dst[0] = false/' \
        's/dst\[0\] = src\[1\]/dst[0] = 1BigInt/' \
        's/dst\[0\] = src\[1\]/dst[0] = src[false]/' \
        's/src: \&\[BigUint\]/src: \&[BigInt]/' \
        's/Some(\[n as BigUint;2\])/Some([n as BigUint;3])/' \
        's/Some(\[n as BigUint;2\])/Some([n as BigInt;2])/' \
        's/Some(\[3BigUint, 3BigUint\])/Some([3BigUint, true])/' \
        's/Some(\[3BigUint, 3BigUint\])/Some([3BigUint])/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/a\[1\] = 1BigUint/a[4] = 1BigUint/' \
        's/a\[1\] ^ a\[0\]/a[4] ^ a[0]/' \
        's/a\[1\] ^ a\[0\]/a[1] ^ a[1]/' \
        's/dst\[0\] = src\[1\]/dst[2+2] = src[1]/' \
        's/dst\[1\] = src\[0\]/dst[1] = src[4]/' \
        's/dst\[1\] = src\[0\]/dst[1] = src[1]/' \
        's/huge >> 255/huge >> 254/' \
        's/read(\&a)/read(\&short)/' \
        's/\[4BigUint;1\]/[5BigUint;1]/' \
        's/n as BigUint;/0 as BigUint;/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
    if [ "$#" = 2 ] && [ "$tool" = "$1" ]; then
        build "$work/input"
        if grep -q '^m_bool admitted=1;' "$work/code.c"; then exit 1; fi
        continue
    fi
    build "$work/input" proposals
    test "$(grep -c '^m_bool admitted=1;' "$work/code.c")" = 6
    "$work/app"
    for change in \
        's/old(dst)@/old(src)@/' \
        's/old(dst)@/old(dst)/' \
        's/dst@ == old(dst)@/dst@ < old(dst)@/' \
        's/ensures !result ==> dst@ == old(dst)@/ensures !result ==> dst@ == old(dst)@.update(0, false)/' \
        's/Some(\[3BigUint;2\])/Some([3BigUint;1])/' \
        's/Some(\[3BigUint;2\])/Some([3BigInt;2])/' \
        's/Some(\[3BigUint;2\])/Some([-1;2])/' \
        's/Some(\[3BigUint;2\])/Some([3BigUint;65536])/' \
        's/Some(\[3BigUint;2\])/Some([true;2])/' \
        's/Some(\[3,4\])/Some([3,a])/' \
        's/\[0,0\] => \[3,2\]/[0,0] => [3]/' \
        's/\[0,0\] => \[3,2\]/[0,0] => [3,-1]/' \
        's/\[0,0\] => \[3,2\]/[0,0] => [3,2BigInt]/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/pick(0) admits/pick(0) forbids/' \
        's/pick(4) forbids/pick(4) admits/' \
        's/Some(\[3BigUint;2\])/Some([4BigUint;2])/' \
        's/\[5\] => \[5\]/[5] => [4]/' \
        's/\[5\] => \[6\]/[5] => [5]/' \
        's/\[0,0\] => \[3,2\]/[0,0] => [2,3]/'; do
        edit "$change"
        build "$work/bad" proposals
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'big-unsigned-array-test passed with six proposals, 39 refusals and 16 traps.'
