#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-absence.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Closed absent record inputs failed (%s)\n' "$1" >&2; exit 1; }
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
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() {
    let n = check::read(7, None);
    assert n == 7;
}
#file check
pub fn read(n: usize, entry: Option<Entry>) -> usize {
    match entry { None => n, Some(x) => x.id, }
}
#spec check
#[derive(Copy)]
pub struct Entry { pub id: usize }
pub fn read(n: usize, entry: Option<Entry>) -> usize
    ensures match entry { None => result == n, Some(x) => result == x.id, };
example read(7, None) == 7;
example read(7, None) != 8;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    if [ "$tool" = "$checked" ]; then
        test "$(grep -c '^m_bool admitted=1;' "$work/test.c")" = 2 || fail proposals
    fi
    "$work/test"
done
trap_bad '/example/s/== 7;/!= 7;/'
trap_bad 's/!= 8;/== 8;/'
for change in 's/7, None) ==/7, 9) ==/' \
    's/7, None) ==/7, None()) ==/' \
    's/7, None) ==/7, Some(7)) ==/' \
    's/7, None) ==/7, None, 0) ==/' \
    's/7, None) ==/7, missing) ==/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Closed absent record inputs passed both modes, 2 traps and 5 refusals."
