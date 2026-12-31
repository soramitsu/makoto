#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boolean-sequence.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Boolean model sequences failed (%s)\n' "$1" >&2; exit 1; }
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
    let flags: [bool; 3] = [true, false, true];
    let n = check::read(&flags, 1);
    assert !n;
}
#file check
pub fn read(flags: &[bool], index: usize) -> bool { flags[index] }
#spec check
spec fn present(values: Seq<bool>, index: int) -> bool
    requires 0 <= index < values.len()
{
    values[index]
}
spec fn at_index(values: Seq<bool>, i: usize) -> bool
    requires i < values.len()
{
    present(values, i as int)
}
pub fn read(flags: &[bool], index: usize) -> bool
    requires index < flags.len()
    ensures result == at_index(flags, index);
example read([true, false, true], 1) == false;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/values\[index\]/!values[index]/'
trap_bad 's/values\[index\]/values[values.len()]/'
trap_bad 's/present(values, i as int)/present(values, -1)/'
trap_bad 's/result == at_index/result != at_index/'
for change in 's/values\[index\]/values[false]/' \
    's/values\[index\]/values[unknown]/' \
    's/values\[index\]/values.len()/' \
    's/values\[index\]/values[index, index]/' \
    's/values.len()/values.len(1)/' \
    's/at_index(flags, index)/at_index(index, index)/' \
    's/at_index(flags, index)/at_index(\&mut flags, index)/' \
    's/Seq<bool>/Seq<u8>/' \
    's/values\[index\]/values.push(false)[index]/' \
    's/values\[index\]/values[index] + 1/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Boolean model sequences passed both modes, 4 traps and 10 refusals."
