#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-branch.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Conditional array field replacement failed (%s)\n' "$1" >&2; exit 1; }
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
    let n = check::sample(1);
    assert n == 1;
}
#file check
pub fn sample(i: usize) -> usize {
    proof {
        assert good(initial(), i);
    }
    i
}
#spec check
struct Walk {
    flags: [bool; 3],
    owners: [usize; 3],
    delta: [i64; 3],
}
spec fn initial() -> Walk {
    Walk { flags: [false; 3], owners: [0; 3], delta: [1i64; 3] }
}
spec fn changed(s: Walk, i: usize, use_old: bool) -> Walk
    requires i < 3
{
    Walk {
        flags: if use_old { s.flags } else { s.flags.update(i, true) },
        owners: if use_old { s.owners } else { s.owners.update(i, 7) },
        delta: if use_old { s.delta } else { s.delta.update(i, -2i64) },
    }
}
spec fn good(s: Walk, i: usize) -> bool
    requires i == 1
{
    let after = changed(s, i, false);
    let before = changed(s, i, true);
    !before.flags[i] && before.delta[1] == 1 && before.owners[i] == 0 && after.flags[i] && !s.flags[i] && after.owners[i] == 7 && s.owners[i] == 0
        && after.delta[i] == -2 && s.delta[i] == 1 && after.delta[0] == 1
}
pub fn sample(i: usize) -> usize
    requires i == 1
    ensures result == 1;
example sample(1) admits 1;
example sample(1) forbids 0;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/update(i, true)/update(i, false)/'
trap_bad 's/update(i, 7)/update(3, 7)/'
trap_bad 's/update(i, -2i64)/update(i, 2i64)/'
trap_bad 's/!s.flags\[i\]/s.flags[i]/'
trap_bad 's/after.delta\[0\]/after.delta[i]/'
trap_bad 's/changed(s, i, true)/changed(s, i, false)/'
for change in 's/update(i, true)/update(i, 1)/' \
    's/update(i, 7)/update(i, false)/' \
    's/update(i, -2i64)/update(i, 2u8)/' \
    's/update(i, true)/update(false, true)/' \
    's/update(i, 7)/update(i, 2, 7)/' \
    's/update(i, 7)/update(i)/' \
    's/update(i, 7)/update(, 7)/' \
    's/s.flags.update/s.owners.update/' \
    's/s.owners.update/s.delta.update/' \
    's/flags: \[bool; 3\]/flags: [bool; 4]/' \
    's/{ s.flags }/{ [false; 2] }/' \
    's/{ s.delta }/{ [0i64; 4] }/' \
    's/{ s.owners }/{ s.flags }/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Conditional array field replacement passed both modes, 6 traps and 13 refusals."
