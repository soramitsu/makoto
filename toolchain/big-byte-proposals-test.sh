#!/bin/sh
# Big integer arguments can describe a whole proposed byte vector. A
# contract checks each proposal, including negative and absent cases.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-byte-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod checks;
fn main() {}
#file checks
pub fn load(data: &[u8]) -> BigUint {
    if data.len() == 0 { return 0; }
    1
}
pub fn signed(n: BigInt) -> Option<Vec<u8>> {
    None
}
pub fn unsigned(n: BigUint) -> Option<Vec<u8>> {
    None
}
#spec checks
pub fn load(data: &[u8]) -> BigUint
    ensures data.len() == 0 ==> result == 0
    ensures data.len() > 0 ==> result == 1;
pub fn signed(n: BigInt) -> Option<Vec<u8>> uses alloc
    ensures match result { Some(bytes) => bytes.len() > 0 && (n >= 0 || bytes[0] == 45), None => true, };
pub fn unsigned(n: BigUint) -> Option<Vec<u8>> uses alloc
    ensures match result { Some(bytes) => n == 0 || bytes.len() != 0, None => true, };
example load([]) == 0;
example load([1]) != 0;
example signed(-18446744073709551616) admits Some([45]);
example signed(-1) forbids Some([1]);
example signed(0) admits None;
example unsigned(18446744073709551616) admits Some([1]);
example unsigned(1) forbids Some([]);
example unsigned(1) admits None;
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
for tool do :; done
build "$tmp/input"
"$tmp/run"
test "$(grep -c 'm_bool admitted=' "$tmp/code.c")" = 8
for change in 's/\[1\]) != 0/[1]) == 0/' 's/-1) forbids/-1) admits/' 's/unsigned(1) forbids/unsigned(1) admits/'; do
    sed "$change" "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected a failed example for $change" >&2; exit 1;
    }
done
for change in 's/unsigned(1) admits/unsigned(-1) admits/' 's/\[45\]/[256]/';do
    sed "$change" "$tmp/input" > "$tmp/bad"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Invalid example accepted for $change" >&2; exit 1;
    }
done
echo 'Big integer and byte proposals passed eight checks, two refusals and three failed examples.'
