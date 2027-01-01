#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-range-table.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Byte range and table comparison failed (%s)\n' "$1" >&2; exit 1; }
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
    let bytes = [4u8, 7, 9, 0];
    assert check::hit(&bytes, 1, 3);
    assert !check::hit(&bytes, 0, 2);
    assert !check::hit(&bytes, 1, 4);
    assert !check::hit(&bytes, 1, 2);
    assert !check::hit(&bytes, 4, 4);
}
#file check
pub fn hit(data: &[u8], i: usize, j: usize) -> bool {
    j - i == 2 && data[i] == 7 && data[i + 1] == 9
}
#spec check
const MATCHED: [u8; 2] = [7, 9];
const OTHER: [u8; 3] = [7, 9, 0];
pub fn hit(data: &[u8], i: usize, j: usize) -> bool
    requires i <= j && j <= data.len()
    ensures result == (data.subrange(i, j) == MATCHED)
    ensures !result == (data.subrange(i, j) != MATCHED)
    ensures result ==> data.subrange(i, j) != OTHER;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/\[7, 9\];/[7, 8];/'
trap_bad 's/!= MATCHED/== MATCHED/'
trap_bad 's/!= OTHER/== OTHER/'
for change in 's/== MATCHED/== UNKNOWN/' \
    's/== MATCHED/<= MATCHED/' \
    's/== MATCHED/== MATCHED[0]/' \
    's/== MATCHED/== true/' \
    's/== MATCHED/== i/' \
    's/MATCHED: \[u8;/MATCHED: [u32;/' \
    's/== MATCHED/== MATCHED.extra/' \
    's/data.subrange(i, j) == MATCHED/OTHER == MATCHED/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Byte range and table comparisons passed both modes, 3 traps and 8 refusals."

