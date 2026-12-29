#!/bin/sh
# Scalar arguments can describe a whole proposed byte vector. A
# contract checks each proposal, including negative and absent cases.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-byte-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod repeat;
fn main() {}
#file repeat
pub fn build(byte: u8, count: usize) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut out,count) { return None; }
    for i in 0usize..count {
        vec_push(&mut out,byte);
    }
    Some(out)
}
#spec repeat
pub fn build(byte: u8, count: usize) -> Option<Vec<u8>> uses alloc
    ensures match result {
        Some(bytes) => bytes.len() == count && forall |i in 0..count| bytes[i] == byte,
        None => true,
    };
example build(1,0) admits Some([]);
example build(255,2) admits Some([255,255]);
example build(9,4) admits None;
example build(1,2) forbids Some([1]);
example build(1,2) forbids Some([1,0]);
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
for tool do :; done
build "$tmp/input"
"$tmp/run"
test "$(grep -c 'm_bool admitted=' "$tmp/code.c")" = 5
for change in 's/forbids Some(\[1\])/admits Some([1])/' 's/forbids Some(\[1,0\])/admits Some([1,0])/' 's/admits None/forbids None/'; do
    sed "$change" "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected a failed example for $change" >&2; exit 1;
    }
done
for change in 's/(255,2)/(256,2)/' 's/\[255,255\]/[255,256]/' 's/Some(\[1\])/Some(true)/';do
    sed "$change" "$tmp/input" > "$tmp/bad"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Invalid example accepted for $change" >&2; exit 1;
    }
done
echo 'Scalar byte proposals passed five checks, three refusals and three failed examples.'
