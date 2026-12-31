#!/bin/sh
# Contract checks compare the complete word slice with its entry snapshot.
set -eu
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-snapshot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
for tool do :; done
cat > "$tmp/input" <<'MKT'
mod words;
use words::edit;
fn main() -> u8 {
    let mut cells = [1u64, 2u64];
    let mut other = [5u64, 6u64];
    if edit(&mut cells, &mut other, false) { return 1; }
    if !edit(&mut cells, &mut other, true) { return 2; }
    if cells[0] != 1 || cells[1] != 3 || other[0] != 5 || other[1] != 6 { return 3; }
    0
}
#file words
pub fn edit(cells: &mut [u64], other: &mut [u64], write: bool) -> bool {
    if write && cells.len() > 1 && cells[1] != u64::MAX {
        cells[1] = cells[1] + 1;
        return true;
    }
    false
}
#spec words
pub fn edit(cells: &mut [u64], other: &mut [u64], write: bool) -> bool
    ensures !result ==> cells@ == old(cells)@
    ensures result ==> cells@ != old(cells)@
    ensures other@ == old(other)@;
example edit([1,2] => [1,2],[5,6] => [5,6],false) admits false;
example edit([1,2] => [1,3],[5,6] => [5,6],true) admits true;
example edit([] => [],[] => [],true) admits false;
example edit([3,u64::MAX] => [3,u64::MAX],[4] => [4],true) admits false;
example edit([4u64;3] => [4,4,5],[3] => [3],false) forbids false;
example edit([8,9] => [8,9],[1] => [1],true) forbids true;
example edit([4,8] => [4,8],[5] => [6],false) forbids false;
MKT
generate() {
    "$tool" < "$1" > "$tmp/code.c"
    test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 7
}
build() {
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/program"
}
mutate() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then echo "Missing edit $1" >&2; exit 1; fi
}
expect_trap() {
    rc=0
    "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
    test "$rc" = 101 && grep -qx 'Makoto runtime check failed' "$tmp/log" || {
        echo "Expected failed contract for $1" >&2; exit 1;
    }
}
# Keep the mixed-type control well typed before changing the receiver.
distinct='s/other: \&mut \[u64\]/other: \&mut [usize]/;s/5u64, 6u64/5usize, 6usize/'
for change in '' "$distinct"; do
    if test -n "$change"; then mutate "$change"; generate "$tmp/bad"; else generate "$tmp/input"; fi
    build
    "$tmp/program"
    build -DMAKOTO_TEST
    "$tmp/program"
done
for change in '/4u64;3/s/forbids/admits/' '/8,9/s/forbids/admits/' '/4,8/s/forbids/admits/' '/1,3/s/admits/forbids/'; do
    mutate "$change"
    generate "$tmp/bad"
    build -DMAKOTO_TEST
    expect_trap "$change"
done
# Execute bad implementations without the example runner.
for change in 's/cells\[1\] + 1/cells[1]/' 's/return true;/return false;/' 's/return true;/other[0] = 7; return true;/'; do
    mutate "$change"
    generate "$tmp/bad"
    build
    expect_trap "$change"
done
for change in 's/== old(cells)@/== old(other)@/' "$distinct;s/== old(cells)@/== old(other)@/" \
    's/== old(cells)@/== old(unknown)@/' 's/== old(cells)@/== old(cells,other)@/' \
    's/== old(cells)@/== old(cells)/' 's/cells@ ==/cells ==/' 's/cells@ ==/cells@@ ==/' \
    's/== old(cells)@/== old(cells)@@/' 's/== old(cells)@/== old(cells)@[0]/' 's/cells@ ==/cells@ <=/'; do
    mutate "$change"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid source' "$tmp/err" || {
        echo "Invalid snapshot accepted for $change" >&2; exit 1;
    }
done
echo 'Word snapshots passed both slice type combinations, seven proposals each, ten rejections and seven runtime traps.'
