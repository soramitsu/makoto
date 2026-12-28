#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-push.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Integer sequence append failed (%s)\n' "$1" >&2; exit 1; }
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
        assert ascending(n as int).len() == n;
        assert ascending(n as int)[0] == 1;
        assert ascending(n as int)[n - 1] == n;
        assert ascending(n as int).push(41).push(42)[41] == 42;
        assert extension(ascending(n as int), 41);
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
spec fn extension(s: Seq<int>, value: int) -> bool {
    s.push(value).len() == s.len() + 1 && s.push(value)[s.len()] == value
}
pub fn sample(n: usize) -> usize
    requires n == 40
    ensures result == 40;
example sample(40) admits 40;
example sample(40) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/\[0\] == 1/[0] == 2/'
trap_bad 's/\[n - 1\]/[n]/'
trap_bad 's/\[41\] == 42/[41] == 41/'
trap_bad 's/\[s.len()\] == value/[s.len()] != value/'
trap_bad 's/s.len() + 1/s.len() + 2/'
for change in 's/\.push(n)/.push(true)/' \
    's/\.push(n)/.push(n, n)/' \
    's/\.push(n)/.push()/' \
    's/\.push(n)/.add(n)/' \
    's/\.push(42)/.push(missing)/' \
    's/\[41\]/[false]/' \
    's/\.len() == n/.len(1) == n/' \
    's/s.push(value)/s.push(false)/' \
    's/\.push(n)/.push(n).len()/' \
    's/let n = check/let ghost = ascending(40); let n = check/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Integer sequence append passed both modes, 5 traps and 10 refusals."
