#!/bin/sh
# An example proposes a value to the contract. Its admissibility does
# not depend on whether the implementation returns that particular value.
set -eu
checked=${1:?expected checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learner-example-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod choices;
fn main() {}
#file choices
pub fn pair(x: u8, y: u16) -> [u16; 2] { [0u16, y] }
pub fn amount(flag: bool, x: i16, other: bool) -> i32 { x as i32 }
#[test]
fn result_is_allowed() { assert pair(3,4)[0] == 0; }
#spec choices
pub fn pair(x: u8, y: u16) -> [u16; 2]
    ensures result[0] <= x
    ensures result[1] == y;
pub fn amount(flag: bool, x: i16, other: bool) -> i32
    ensures flag && !other ==> result <= x;
example pair(3, 4) admits [2, 4];
example pair(3, 4) forbids [2, 5];
example amount(true, -300, false) admits -2147483648;
example amount(true, -300, false) forbids 2147483647;
MKT
build() {
    "$checked" < "$1" > "$tmp/tests.c"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/tests.c")" -eq 4 ]
    set -- -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/tests.c" -o "$tmp/tests"
}
build "$tmp/input"
"$tmp/tests"
for edit in 's/admits \[2, 4\]/admits [4, 4]/' 's/forbids \[2, 5\]/forbids [2, 4]/' \
    's/admits -2147483648/admits -299/' 's/forbids 2147483647/forbids -300/' 's/== 0;/== 1;/'
do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/tests" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" -eq 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || exit 1
done
for edit in 's/admits \[2, 4\]/admits [2]/' 's/admits \[2, 4\]/admits [2, 65536]/' \
    's/pair(3, 4) admits/pair(256, 4) admits/' 's/amount(true,/amount(1,/'
do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    rc=0
    "$checked" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/log" || rc=$?
    [ "$rc" -eq 1 ] && grep -q 'unsupported or invalid' "$tmp/log" || exit 1
done
echo 'Checked four contract proposals, a package test and nine refusals.'
