#!/bin/sh
# Closed Result proposals must check both payload types, including named constants.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-closed-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Result proposal check failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod words;
fn main() {
    assert words::read(b"abc", 3) == Ok(3);
    assert words::read(b"", 2) == Err(8);
}
#file words
pub fn read(s: &[u8], requested: u32) -> Result<u32, u8> {
    if requested as usize == s.len() { return Ok(requested); }
    Err(NO_SIZE)
}
#spec words
const SIZE: u32 = 3;
const NO_SIZE: u8 = 8;
pub fn read(s: &[u8], requested: u32) -> Result<u32, u8>
    requires requested <= 10
    ensures match result {
        Ok(value) => requested as usize == s.len() && value == requested,
        Err(code) => requested as usize != s.len() && code == NO_SIZE,
    };
example read(b"abc", 3) == Ok(SIZE);
example read(b"", 2) == Err(NO_SIZE);
example read(b"abc", 3) != Err(NO_SIZE);
example read(b"abc", 2) != Ok(2);
example read(b"", 2) != Err(5);
example read(b"abc", 3) != Ok(u32::MAX);
MKT
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/case.c" -o "$tmp/program"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "missing $1"; fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/case.c"
    build
    "$tmp/program" || fail application
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq 6 ] || fail coverage
build -DMAKOTO_TEST
"$tmp/program" || fail proposals
while IFS= read -r change; do
    mutate "$change"
    "$checked" < "$tmp/mutant" > "$tmp/case.c"
    build -DMAKOTO_TEST
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "missing trap $change"
done <<'TRAPS'
s/== Ok(SIZE)/!= Ok(SIZE)/
s/== Err(NO_SIZE)/== Err(7)/
s/2) != Ok(2)/2) == Ok(2)/
s/3) != Err(NO_SIZE)/3) == Err(NO_SIZE)/
s/2) != Err(5)/11) != Err(5)/
TRAPS
while IFS= read -r change; do
    mutate "$change"
    rc=0
    "$checked" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $change"
done <<'CHANGES'
s/Ok(SIZE)/Ok(NO_SIZE)/
s/Ok(SIZE)/Ok(requested)/
s/Ok(SIZE)/Ok(UNKNOWN)/
s/Ok(SIZE)/Ok(SIZE, 1)/
s/Ok(SIZE)/Ok(SIZE + 0)/
s/Ok(SIZE)/Ok(u8::MAX)/
s/Ok(SIZE)/Some(SIZE)/
s/Ok(SIZE)/Ok(4294967296)/
s/== Err(NO_SIZE)/== Err(256)/
s/== Err(NO_SIZE)/== Err(SIZE)/
s/== Err(NO_SIZE)/== Err(s)/
s/== Err(NO_SIZE)/== Err(false)/
CHANGES
echo 'Six scalar Result proposals, five traps and 12 malformed proposals passed.'
