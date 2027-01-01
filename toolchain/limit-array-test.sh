#!/bin/sh
# A primitive array bound carries its declaring type, including zero repeats.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-limit-array.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn main() {
    let mut mem = [usize::MAX; 21];
    mem[2] = 5;
    assert mem[2] == 5 && mem[20] == usize::MAX;
    let lows = [usize::MIN; 2];
    assert lows[1] == 0;
    let both = [usize::MIN, usize::MAX];
    assert both[1] == usize::MAX;
    let empty = [usize::MAX; 0];
    assert empty.len() == 0;
    let bytes = [u8::MAX; 2];
    let halves = [u16::MAX; 2];
    let ints = [u32::MAX; 2];
    let words = [u64::MAX; 2];
    let negative = [i64::MIN; 2];
    let huge = [u128::MAX; 2];
    assert bytes[0] == 255 && halves[0] == 65535;
    assert ints[1] == u32::MAX && words[1] == u64::MAX;
    assert negative[1] == i64::MIN && huge[1] == u128::MAX;
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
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
    for change in 's/usize::MAX; 21/usize::BAD; 21/' \
        's/usize::MAX; 21/unknown::MAX; 21/' \
        's/usize::MAX; 21/usize::MAX; false/' \
        's/usize::MAX; 21/usize::MAX; 65536/' \
        's/usize::MAX; 21/usize::MAX; 21,/' \
        's/usize::MAX; 21/usize::MAX; 20 + 1/' \
        's/usize::MAX; 0/usize::missing; 0/' \
        's/usize::MAX; 0/usize::MAX(); 0/' \
        's/usize::MIN, usize::MAX/usize::MIN, u64::MAX/' \
        's/usize::MIN, usize::MAX/usize::MIN, false/' \
        's/let mut mem/let mem/' \
        's/let mut mem/let mut mem: [u64; 21]/' \
        's/let mut mem/let mut mem: [usize; 20]/' \
        's/let halves/let halves: [u32; 2]/' \
        's/let halves/let halves: [u16; 1]/' \
        's/let words/let words: [usize; 2]/' \
        's/let negative/let negative: [u64; 2]/' \
        's/u128::MAX; 2/u128::X; 2/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/mem\[2\] = 5/mem[21] = 5/' \
        's/mem\[20\] == usize::MAX/mem[20] == 5/' \
        's/lows\[1\] == 0/lows[1] == 1/' \
        's/empty.len() == 0/empty[0] == usize::MAX/' \
        's/halves\[0\] == 65535/halves[0] == 0/' \
        's/huge\[1\] == u128::MAX/huge[1] == 0/' \
        's/negative\[1\] == i64::MIN/negative[1] == 0/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'limit-array-test passed with 18 refusals and seven traps.'
