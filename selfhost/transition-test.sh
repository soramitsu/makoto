#!/bin/sh
# Closed examples prescribe every post-state simultaneously. Count the
# emitted checks, then make sure faults in either output are observable.
set -eu
checked=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-transitions.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
fail() { echo "Transition example regression ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
mod state;
fn main() {}
#file state
pub fn step(out: &mut Vec<u8>, buf: &mut [u8]) -> Result<usize,i64> uses alloc {
    if buf.len() == 0 { return Err(-7i64); }
    if !vec_try_reserve(&mut out, 1) { return Err(-7i64); }
    vec_push(&mut out, buf[0]);
    buf[0] = 0;
    return Ok(out.len());
}
pub fn sizes(a: &mut [usize], b: &mut [u64]) -> bool {
    return true;
}
#spec state
pub fn step(out: &mut Vec<u8>, buf: &mut [u8]) -> Result<usize,i64>
    uses alloc
    ensures is_ok(result) ==> unwrap_spec(result) == out.len()
    ensures is_ok(result) ==> buf.len() > 0 && buf[0] == 0 && out.len() == old(out).len() + 1
    ensures is_ok(result) ==> out[old(out).len()] == old(buf)[0]
    ensures is_err(result) ==> err_spec(result) == -7i64;
example step([1] => [1,9], [9] => [0]) == Ok(2);
example step([] => [], [] => []) == Err(-7i64);
example step([] => [9], [9] => [9]) != Ok(1);
pub fn sizes(a: &mut [usize], b: &mut [u64]) -> bool
    ensures result ==> a.len() == old(a).len() && b.len() == old(b).len()
    ensures result ==> a.len() > 0 && b.len() > 0 && a[0] == b[0];
example sizes([1] => [3], [2] => [3]) == true;
example sizes([1] => [2], [2] => [3]) != true;
MKT
run() {
    "$checked" < "$tmp/test" > "$tmp/test.c" || fail "$1"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 5 ] || fail 'example count'
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/bin"
    rc=0
    "$tmp/bin" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = "$2" ] || fail "$1 exited $rc"
}
reject() {
    sed "$2" "$tmp/input" > "$tmp/test"
    rc=0
    "$checked" < "$tmp/test" > "$tmp/test.c" 2> "$tmp/log" || rc=$?
    [ "$rc" = 1 ] && [ -s "$tmp/log" ] || fail "$1"
}
cp "$tmp/input" "$tmp/test"
run transitions 0
sed 's/=> \[1,9\]/=> [1,8]/' "$tmp/input" > "$tmp/test"
run vector 101
sed 's/\[9\] => \[0\]/[9] => [4]/' "$tmp/input" > "$tmp/test"
run slice 101
sed 's/== Err(-7i64)/== Err(-8i64)/' "$tmp/input" > "$tmp/test"
run sign 101
sed 's/!= Ok(1)/== Ok(1)/' "$tmp/input" > "$tmp/test"
run negative 101
reject short-slice 's/\[9\] => \[0\]/[9] => []/'
reject missing-output 's/\[1\] => \[1,9\]/[1]/'
reject element-width 's/=> \[1,9\]/=> [1,256]/'
reject second-length 's/\[2\] => \[3\]/[2] => [3,4]/'
reject first-length 's/\[1\] => \[3\]/[1] => [3,4]/'
echo 'Five multiple-output examples passed with four runtime traps and five compiler refusals.'
