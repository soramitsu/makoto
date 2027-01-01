#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pattern-copy.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional array arm copy failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct State { id: u32, bytes: [u8; 4] }

fn take(ok: bool) -> Option<[u8; 4]> {
    if ok { return Some([7u8, 4, 8, 3]); }
    return None;
}

fn extract(ok: bool) -> u32 {
    let v = State { id: 11, bytes: [2u8; 4] };
    let saved = take(ok);
    let mut key = match saved {
        Some(v) => v,
        None => { return v.id; }
    };
    assert key[0] == 7 && key[2] == 8;
    key[0] = 77;
    assert v.bytes[0] == 2;
    let copy = match saved {
        None => { return 0; }
        Some(v) => v,
    };
    assert copy[0] == 7 && key[0] == 77;
    return v.id + 1;
}
fn main() {
    assert extract(true) == 12;
    assert extract(false) == 11;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    for change in 's/Some(v) => v,/Some(v) => v.id,/' \
        's/Some(v) => v,/Some(v) => v[0],/' \
        's/Some(v) => v,/Some(v) => \&v,/' \
        's/Some(v) => v,/Some(v) => missing,/' \
        's/let mut key =/let mut key: [u8; 3] =/' \
        's/let mut key =/let mut key: [u32; 4] =/' \
        's/return v.id + 1;/return v[0] as u32;/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
trap_bad 's/key\[2\] == 8/key[2] == 9/'
trap_bad 's/v.bytes\[0\] == 2/v.bytes[0] == 7/'
echo "Optional array arm copies passed both modes, two traps and seven refusals per mode."
