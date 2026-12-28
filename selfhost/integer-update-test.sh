#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-update.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Integer sequence replacement failed (%s)\n' "$1" >&2; exit 1; }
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
    let n = check::sample(3);
    assert n == 3;
}
#file check
pub fn sample(n: usize) -> usize {
    proof {
        assert written(n as int).len() == 3;
        assert written(n as int)[0] == 1;
        assert written(n as int)[2] == 3;
        assert written(n as int).update(1, -5)[1] == -5;
        assert written(n as int).update(1, 9).push(4)[3] == 4;
        assert preserved(written(n as int), 18446744073709551615u64 as int);
    }
    n
}
#spec check
spec fn written(n: int) -> Seq<int>
    requires 0 <= n <= 3
    decreases n
{
    if n == 0 { [0, 0, 0] } else {
        let prior = written(n - 1);
        if prior.len() == 3 { prior.update(n - 1, n) } else { prior }
    }
}
spec fn preserved(s: Seq<int>, value: int) -> bool {
    s.len() == 3 && s[1] == 2 && s.update(1, value)[1] == value && s[1] == 2
}
pub fn sample(n: usize) -> usize
    requires n == 3
    ensures result == 3;
example sample(3) admits 3;
example sample(3) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/\[0\] == 1/[0] == 3/'
trap_bad 's/update(1, -5)/update(3, -5)/'
trap_bad 's/update(1, -5)/update(1, 5)/'
trap_bad 's/\[3\] == 4/[3] == 3/'
trap_bad 's/\[1\] == value/[1] != value/'
trap_bad 's/prior.update(n - 1/prior.update(n/'
for change in 's/update(1, -5)/update(false, -5)/' \
    's/update(1, -5)/update(1, true)/' \
    's/update(1, -5)/update(1, -5, 1)/' \
    's/update(1, -5)/update(1)/' \
    's/update(1, -5)/update(, -5)/' \
    's/update(1, -5)/update(1,)/' \
    's/update(1, -5)/update()/' \
    's/update(1, -5)/replace(1, -5)/' \
    's/update(1, -5)/update(1, unknown)/' \
    's/prior.update(n - 1, n)/prior.update(n - 1, prior)/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Integer sequence replacement passed both modes, 6 traps and 10 refusals."
