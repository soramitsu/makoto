#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-store.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Fixed array match assignment failed (%s)\n' "$1" >&2; exit 1; }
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
fn select(ok: bool) -> Option<[u8; 4]> {
    if ok { return Some([1u8, 2, 3, 4]); }
    return None;
}
fn copy(ok: bool) -> u8 {
    let mut current = match select(true) {
        Some(initial) => initial,
        None => { return 0; }
    };
    current[0] = 7;
    let mut n: usize = 0;
    while n < 3
        decreases 3 - n
    {
        let next = select(ok);
        current = match next {
            Some(h) => h,
            None => { return current[0]; }
        };
        assert current[0] == 1 && current[3] == 4;
        current[0] = 8;
        let reused = match next {
            Some(h) => h,
            None => { return 0; }
        };
        assert reused[0] == 1;
        n += 1;
    }
    return current[0];
}
fn main() {
    assert copy(true) == 8;
    assert copy(false) == 7;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/current = match next/unbound = match next/' \
        's/Some(h) => h,/Some(h) => h[0],/' \
        's/Some(h) => h,/Some(h) => \&h,/' \
        's/Some(h) => h,/Some(h) => [1u8;3],/' \
        's/Some(h) => h,/Some(h) => [1u32;4],/' \
        's/None => { return current/Some(h) => { return current/' \
        's/current = match next/current[0] = match next/' \
        's/let mut current =/let current =/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
trap_bad 's/current\[3\] == 4/current[3] == 5/'
trap_bad 's/reused\[0\] == 1/reused[0] == 8/'
echo "Match assignments passed both modes, two traps and eight refusals per mode."
