#!/bin/sh
# Infer a grouped conditional from its value branch while checking both sides.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-grouped-conditional.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn choose(a: u64, b: u64, subtract: bool, mask: u64) -> u64 {
    let selected = (if subtract { a -% b } else { a +% b }) & mask;
    selected
}
fn main() {
    let x = choose(0, 1, true, 0xffffffffu64);
    let y = choose(u64::MAX, 1, false, u64::MAX);
    let z = choose(13, 10, true, 7);
    let product = (if true { 5u32 } else { 7u32 }) * 3;
    let shifted = (if false { 1u64 } else { 3u64 }) << 2;
    let comparison = (if true { 4u64 } else { 1u64 }) > 1;
    let value = (if false { 3u32 } else { 9u32 }) as u64;
    assert x == 0xffffffffu64 && y == 0 && z == 3;
    assert product == 15 && shifted == 12 && comparison && value == 9;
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
    for change in 's/if subtract/if a/' \
        's/a -% b/false/' \
        's/a +% b/true/' \
        's/a +% b/4u32/' \
        's/a -% b/missing/' \
        's/a +% b/missing/' \
        's/}) \& mask/}) \& missing/' \
        's/}) \& mask/}) \& true/' \
        's/}) \& mask/}) \& 4u32/' \
        's/else { 7u32 }/else { 7u64 }/' \
        's/else { 7u32 }/else { true }/' \
        's/else { 7u32 }/else { missing }/' \
        's/1u64 } else { 3u64/1u32 } else { 3u64/' \
        's/<< 2/<< false/' \
        's/}) > 1/}) > true/' \
        's/if false { 3u32/if 1 { 3u32/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/a -% b/a - b/' \
        's/a +% b/a + b/' \
        's/if subtract/if !subtract/' \
        's/product == 15/product == 14/' \
        's/shifted == 12/shifted == 6/' \
        's/}) > 1/}) < 1/' \
        's/value == 9/value == 3/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'grouped-conditional-test passed with 16 refusals and seven traps.'
