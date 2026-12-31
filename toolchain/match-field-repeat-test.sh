#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-field-repeat.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Matched array fields and repeats failed (%s)\n' "$1" >&2; exit 1; }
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
    let result1 = check::pack([7u8, 8], true);
    let result2 = check::pack([8u8, 9], false);
    assert match result1 { Some(r) => r.id == 4, None => false, };
    assert match result2 { Some(r) => false, None => true, };
}
#file check
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row> {
    if !ok { return None; }
    Some(Row { ip: ip, pad: [0u8; 2], tags: [4u64; 2], id: 4 })
}
#spec check
#[derive(Copy)]
pub struct Row { pub ip: [u8; 2], pub pad: [u8; 2], pub tags: [u64; 2], pub id: usize }
pub fn pack(ip: [u8; 2], ok: bool) -> Option<Row>
    ensures !ok ==> match result { Some(p) => false, None => true, }
    ensures match result {
        Some(a) => a.id == 4 && a.ip == ip && ip == a.ip && a.tags == [4u64; 2] && a.pad == [0u8; 2],
        None => !ok,
    };
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/a.tags ==/a.tags !=/'
trap_bad 's/a.pad ==/a.pad !=/'
trap_bad 's/a.tags == \[4u64; 2\]/a.tags == [5u64; 2]/'
for change in 's/a.tags == \[4u64; 2\]/a.tags == [4u64; 3]/' \
    's/a.pad == \[0u8; 2\]/a.pad == [0u8; 1]/' \
    's/a.pad == \[0u8; 2\]/a.pad == [0u32; 2]/' \
    's/a.pad ==/a.ip </' \
    's/a.pad ==/a.bad !=/' \
    's/a.tags ==/a.tags[0] ==/' \
    's/a.pad == \[0u8; 2\]/a.pad == [missing; 2]/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Matched array fields and repeats passed both modes, 3 traps and 7 refusals."
