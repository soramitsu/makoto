#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-last-record.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Moving a local record into the final argument failed (%s)\n' "$1" >&2; exit 1; }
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
    let mut dest: usize = 0;
    let ok = check::write(&mut dest);
    assert ok && dest == 2;
}
#file check
struct Key { data: [u8; 3], length: usize }
fn apply(out: &mut usize, k: Key) -> bool
    ensures result && out == k.length
{
    out = k.length;
    true
}
pub fn write(out: &mut usize) -> bool
    ensures result && out == 2
{
    let item = Key { data: [7u8; 3], length: 2 };
    assert item.length == 2;
    let ok = apply(&mut out, item);
    ok
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/assert item.length == 2/assert item.length == 3/'
trap_bad 's/out == 2/out == 3/'
for change in 's/    ok$/    ok \&\& item.length == 2/' \
    's/apply(\&mut out, item)/apply(\&mut item.length, item)/' \
    's/    ok$/    apply(\&mut out, item)/' \
    's/let ok = apply/let duplicate = item; let ok = apply/' \
    's/\&mut out, item/\&mut out, item.data/' \
    's/\&mut out, item/\&mut out, \&item/' \
    's/k: Key/k: usize/' \
    's/\&mut out, item/\&mut out, missing/' \
    's/\[7u8; 3\]/[7u8; 4]/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Moving a local record into the final argument passed both modes, 2 traps and 9 refusals."
