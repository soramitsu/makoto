#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed-model.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Indexed model result check failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() {
    let input = [1u8, 14u8, 13u8, 1u8, 0u8, 0u8, 0u8, 8u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    assert api::accepts(&input);
    assert api::other();
}
#file api
pub fn accepts(data: &[u8]) -> bool { true }
pub fn other() -> bool { true }
#spec api
spec fn short_fields(n: int, version: u8) -> [u8; 16]
    requires 0 <= n <= 114
{
    [1u8, version, (n + 13) as u8, 1, 0, 0, 0, (n + 8) as u8, n as u8, 0, 0, 0, 0, 0, 0, 0]
}
spec fn short_header(data: Seq<u8>, at: int, end: int) -> bool {
    0 <= at && at + 16 <= end <= at + 130 && end <= data.len()
        && (forall |i in 0..16| data[at + i] == short_fields(end - at - 16, data[at + 1])[i])
}
pub fn accepts(data: &[u8]) -> bool
    ensures result ==> short_header(data, 0, data.len() as int);
spec fn halves() -> [u16; 2] { [10u16, 11u16] }
spec fn mid() -> [u32; 1] { [12u32; 1] }
spec fn wide() -> [u64; 1] { [13u64; 1] }
pub fn other() -> bool
    ensures result && halves()[1] == 11 && 12 == mid()[0] && wide()[0] > mid()[0];
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
for edit in 's/\[i\])/[unknown])/' 's/\[i\])/[true])/' 's/\[i\])/[i, i])/' \
    's/\[i\])/[i][0])/' 's/\[i\])/[])/' 's/halves()\[1\]/halves(1)[1]/' \
    's/wide()\[0\]/missing()[0]/' 's/12 == mid()/true == mid()/' \
    's/end - at - 16, data/end - at - 16, false/' 's/short_fields(end/accepts(end/'
do
    mutate "$edit"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$edit"
done
trap_bad 's/\[i\])/[16])/'
trap_bad 's/halves()\[1\]/halves()[2]/'
trap_bad 's/mid()\[0\]/mid()[1]/'
trap_bad 's/wide()\[0\]/wide()[1]/'
trap_bad 's/13u8/15u8/'
echo 'Indexed model results passed four widths, five traps and ten refusals.'

