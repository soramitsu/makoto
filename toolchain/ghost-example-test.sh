#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-example.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Ghost proposal failed (%s)\n' "$1" >&2; exit 1; }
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
fn observed(rows: &[u32], ghost before: int, ghost limit: int) -> bool
    requires 0 <= before && before < limit
    requires rows.len() <= limit
    ensures result == (before < rows.len())
{
    rows.len() != 0
}
fn signed(ghost value: int) -> bool
    requires value < 0
    ensures result == (value == -3)
{
    true
}
example observed([2u32, 5], 0, 4) == true;
example observed([7u32], 2, 3) forbids true;
example observed([0u32; 2], 1, 5,) admits true;
example signed(-3) == true;
example signed(-5) == false;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 5 ] || fail 'proposal count'
    [ "$(grep -c '^zrestore(proposal_base);' "$work/test.c")" -eq 5 ] || fail 'snapshot cleanup'
    "$work/test"
    trap_bad 's/, 0, 4)/, 0, 1)/'
    trap_bad 's/, 2, 3)/, 3, 3)/'
    trap_bad 's/forbids true/admits true/'
    trap_bad 's/signed(-3)/signed(-4)/'
    trap_bad 's/signed(-5)/signed(5)/'
    for change in 's/0, 4)/0)/' \
        's/0, 4)/0, 4, 3)/' \
        's/0, 4)/false, 4)/' \
        's/0, 4)/0, before)/' \
        's/0, 4)/0, 4 + 1)/' \
        's/-3) == true/value) == true/' \
        's/-3) == true/--3) == true/' \
        's/ghost before: int/before: int/' \
        's/ghost limit: int/ghost limit: u64/' \
        's/rows.len() != 0/before != 0/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "$change"
    done
done
echo "Ghost parameters passed five proposals, five traps and ten refusals in both modes."
