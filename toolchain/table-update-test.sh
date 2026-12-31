#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-table-update.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Table update failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST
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
mod scan;
fn main() {}
#file scan
const TABLE: [u8; 4] = b"abcd";
const WRONG: [u32; 4] = [3u32; 4];

fn reads(data: &[u8], pos: usize) -> u8
    requires pos < data.len()
    ensures result == data[pos]
{
    data[pos]
}
example reads(TABLE, 0) == 97;
example reads(TABLE.update(0, 255), 0) == 255;
example reads(TABLE.update(0, 120u8).update(0, 1), 0) admits 1;
example reads(TABLE.update(3, 55), 3) forbids 100;
example reads(TABLE, 3) == 100;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 5 ] || fail 'proposal count'
    "$work/test"
    trap_bad 's/, 0) == 255/, 0) == 97/'
    trap_bad 's/admits 1/admits 120/'
    trap_bad 's/forbids 100/admits 100/'
    trap_bad 's/, 3) == 100/, 3) == 55/'
    trap_bad 's/255), 0)/255), 4)/'
    for change in 's/update(0, 255)/update(4, 255)/' \
        's/update(0, 255)/update(-1, 255)/' \
        's/update(0, 255)/update(0, 256)/' \
        's/update(0, 255)/update(0, 1u32)/' \
        's/update(0, 255)/update(0, true)/' \
        's/update(0, 255)/update(0, 5, 3)/' \
        's/update(0, 255)/update(pos, 3)/' \
        's/update(0, 255)/set(0, 255)/' \
        's/TABLE.update(0, 255)/WRONG.update(0, 255)/' \
        's/TABLE.update(0, 255)/OTHER.update(0, 255)/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Constant table updates passed five proposals, five traps and ten refusals in both modes."
