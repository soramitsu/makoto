#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sequence-branch.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Integer sequence branches failed (%s)\n' "$1" >&2; exit 1; }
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
    let n = check::sample(40);
    assert n == 40;
}
#file check
pub fn sample(n: usize) -> usize {
    proof {
        assert branches(ascending(n as int));
        assert ascending(n as int).len() == n;
    }
    n
}
#spec check
spec fn ascending(n: int) -> Seq<int>
    requires n >= 0
    decreases n
{
    if n == 0 { Seq::empty() } else { ascending(n - 1).push(n) }
}
spec fn branches(s: Seq<int>) -> bool {
    let left = s.push(41);
    let right = s.push(-1);
    let grown = left.push(42);
    let other = left.push(-2);
    s.len() == 40 && s[39] == 40 && left.len() == 41 && left[40] == 41
        && right[40] == -1 && grown[40] == 41 && grown[41] == 42
        && other[41] == -2 && other[40] == 41 && left[40] == 41 && s[39] == 40
}
pub fn sample(n: usize) -> usize
    requires n == 40
    ensures result == 40;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/right\[40\] == -1/right[40] == 41/'
trap_bad 's/grown\[41\] == 42/grown[41] == -2/'
trap_bad 's/other\[41\] == -2/other[41] == 42/'
trap_bad 's/left.len() == 41/left.len() == 42/'
trap_bad 's/s\[39\] == 40/s[39] == 41/'
for change in 's/s.push(41)/s.push(true)/' \
    's/left.push(-2)/left.push(missing)/' \
    's/grown\[41\]/grown[false]/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Integer sequence branches passed both modes, 5 traps and 3 refusals."
