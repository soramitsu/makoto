#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-borrowed-snapshot.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Fixed snapshots through mutable parameters failed (%s)\n' "$1" >&2; exit 1; }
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
    let mut data: [u8; 3] = [7, 8, 9];
    check::replace(&mut data);
    assert data[0] == 0;
}
#file check
pub fn replace(data: &mut [u8; 3]) {
    ghost let before = data;
    data[0] = 0;
    proof { inspect(before, data); }
}
#spec check
pub fn replace(data: &mut [u8; 3])
    requires data[0] == 7
    ensures data[0] == 0;
#proof check
lemma inspect(prior: [u8; 3], now: [u8; 3])
    requires prior[0] == 7 && now[0] == 0
    ensures prior[0] != now[0]
{
    assert prior[0] != now[0];
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/prior\[0\] == 7/prior[0] == 8/'
trap_bad 's/now\[0\] == 0/now[0] == 7/'
trap_bad 's/inspect(before, data)/inspect(data, data)/'
for change in 's/prior: \[u8; 3\]/prior: [u8; 4]/' \
    's/\&mut \[u8; 3\]/\&mut [u8]/g' \
    's/before = data;/before = data@;/' \
    's/before = data;/before = data[0];/' \
    's/inspect(before, data)/inspect(\&before, data)/' \
    's/inspect(before, data)/inspect(before, before@)/' \
    's/data\[0\] = 0;/before[0] = 0;/' \
    's/data\[0\] = 0;/data[0] = before[1];/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Fixed snapshots through mutable parameters passed both modes, 3 traps and 8 refusals."
