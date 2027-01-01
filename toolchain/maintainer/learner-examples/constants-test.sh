#!/bin/sh
# Proposals and ordinary expressions must resolve the same declaration.
set -eu
checked=${1:?expected the private checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learner-constants.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
mod values;
fn main() {}
#file values
pub fn raised(x: BigInt) -> BigInt { BASE + x }
pub fn magnitude(x: BigUint) -> BigUint { if x >= LIMIT { x - LIMIT } else { LIMIT - x } }
#[test]
fn verify_bounds() {
    assert raised(1) == -340282366920938463463374607431768211456;
    assert magnitude(2) == 1606938044258990275541962092341162602522202993782792835301375;
}
#spec values
pub const BASE: BigInt = -340282366920938463463374607431768211457;
pub const LIMIT: BigUint = 1606938044258990275541962092341162602522202993782792835301377;
pub fn raised(x: BigInt) -> BigInt ensures result == BASE + x;
pub fn magnitude(x: BigUint) -> BigUint
    ensures x >= LIMIT ==> result == x - LIMIT
    ensures x < LIMIT ==> result == LIMIT - x;
example raised(0) admits BASE;
example raised(BASE) forbids BASE;
example magnitude(LIMIT) admits 0;
example magnitude(0) forbids 0;
MKT
compile() {
    "$checked" < "$1" > "$tmp/checked.c"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq 4 ] || exit 1
    set -- -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/checked.c" -o "$tmp/tests"
}
compile "$tmp/source"
"$tmp/tests"
for edit in 's/admits BASE/forbids BASE/' 's/magnitude(LIMIT) admits 0/magnitude(LIMIT) admits 1/' \
    's/BASE + x }/BASE - x }/' 's/1377;/1378;/'
do
    sed "$edit" "$tmp/source" > "$tmp/changed"
    compile "$tmp/changed"
    rc=0
    "$tmp/tests" > "$tmp/out" 2>&1 || rc=$?
    [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/out" || exit 1
done
for edit in 's/BigUint = 1/BigUint = -1/' 's/BASE: BigInt = -.*/BASE: BigInt = 1 + 2;/' \
    's/admits BASE/admits x/' 's/admits BASE/admits MISSING/' \
    's/LIMIT: BigUint = .*/LIMIT: BigUint = 5i64;/' 's/BASE: BigInt = -.*/BASE: BigInt = -;/'
do
    sed "$edit" "$tmp/source" > "$tmp/changed"
    rc=0
    "$checked" < "$tmp/changed" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] && grep -q 'unsupported or invalid' "$tmp/error" ||
        { echo "expected refusal after $edit" >&2; exit 1; }
done
echo 'Checked named wide integers, four proposals and ten negative controls.'
