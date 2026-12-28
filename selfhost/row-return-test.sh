#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-return.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Fixed row return check failed (%s)\n' "$1" >&2; exit 1; }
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
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)]
struct Slot { id: u32, tag: u8 }
#[derive(Copy)]
struct Other { id: u32, tag: u8 }
const BLANK: Slot = Slot { id: 0, tag: 0 };
fn make(seed: Slot) -> [Slot; 4] {
    let mut t: [Slot; 4] = [BLANK; 4];
    t[1] = seed;
    for j in 2usize..4usize {
        t[j] = t[j - 1];
    }
    t
}
fn empty() -> [Slot; 0] {
    let none: [Slot; 0] = [];
    return none;
}
fn main() {
    let seed = Slot { id: 23, tag: 5 };
    let mut first: [Slot; 4] = make(seed);
    let second: [Slot; 4] = make(seed);
    let zero: [Slot; 0] = empty();
    first[3] = BLANK;
    assert first[3].id == 0;
    assert second[3].id == 23;
    assert second[0].tag == 0;
    assert zero.len() == 0;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    trap_bad 's/first\[3\] =/first[4] =/'
    trap_bad 's/zero.len() == 0/zero[0].tag == 0/'
    for change in 's/-> \[Slot; 4\]/-> [Slot; 5]/' \
        's/-> \[Slot; 4\]/-> [Other; 4]/' \
        's/-> \[Slot; 4\]/-> \&[Slot; 4]/' \
        's/-> \[Slot; 4\]/-> \&mut [Slot; 4]/' \
        's/-> \[Slot; 0\]/-> [Slot; 1]/' \
        's/second: \[Slot; 4\]/second: [Slot; 3]/' \
        's/second: \[Slot; 4\]/second: [Other; 4]/' \
        's/make(seed);/make(0);/' 's/make(seed);/make();/' \
        's/^    t$/    seed/' 's/^    t$/    t[0]/' \
        's/return none;/return missing;/' 's/= empty();/= make(seed);/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
    done
done
echo 'Fixed row returns passed both modes, two traps and 13 refusals.'
