#!/bin/sh
# Keep model integers, signed values, subexpressions and machine-word
# identifiers distinct at a checked index.
set -eu
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-typed-index.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
for tool do :; done
cat > "$tmp/input" <<'MKT'
mod positions;
use positions::read;
fn main() -> u8 {
    if read(b"at",1,1) != 116 { return 1; }
    if read(b"y",0,0) != 121 { return 2; }
    0
}
#file positions
lemma same(xs: Seq<u8>, k: int, i: usize)
    ensures xs[k] == xs[i]
    ensures xs[k+0] == xs[i]
    ensures forall |j in 0..xs.len()| xs[j] == xs[j]
{}
pub fn read(xs: &[u8], i: usize, k: i64) -> u8 {
    proof { same(xs@,k,i); }
    if i < xs.len() { return xs[i]; }
    0
}
#spec positions
pub fn read(xs: &[u8], i: usize, k: i64) -> u8
    ensures result == xs[i]
    ensures result == xs[k]
    ensures result == xs[i+0];
example read([4,9],1,1) admits 9;
example read([4,9],0,0) forbids 9;
MKT
generate() {
    "$tool" < "$1" > "$tmp/code.c"
    test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 2
}
compile() {
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/program"
}
mutate() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then echo "Missing edit $1" >&2; exit 1; fi
}
expect_trap() {
    rc=0
    "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
    test "$rc" = 101 && grep -qx 'Makoto runtime check failed' "$tmp/log" || {
        echo "Expected failed index for $1" >&2; exit 1;
    }
}
generate "$tmp/input"
awk '
    /^index_t.* = [qz]fit\(/ {
        word = previous ~ /^m_usize t[0-9_]+ = (v_i|q_v_j);$/
        if (word != ($0 ~ / = qfit\(/) || $0 !~ /,UINT64_MAX\);$/) exit 1
        if (word) plain++
        else general++
    }
    {previous=$0}
    END {if (!plain || !general) exit 1}
' "$tmp/code.c"
compile
"$tmp/program"
compile -DMAKOTO_TEST
"$tmp/program"
for change in 's/1,1) admits 9/1,-1) admits 9/' 's/1,1) admits 9/usize::MAX,1) admits 9/' \
    's/1,1) admits 9/2,1) admits 9/' 's/1,1) admits 9/1,i64::MAX) admits 9/' \
    's/xs\[i+0\]/xs[i+usize::MAX]/' 's/xs\[i+0\]/xs[i+18446744073709551616]/' \
    's/xs\[i+0\]/xs[i-2]/'; do
    mutate "$change"
    generate "$tmp/bad"
    compile -DMAKOTO_TEST
    expect_trap "$change"
done
for change in 's/xs\[k+0\]/xs[k+18446744073709551616]/' 's/xs\[k+0\]/xs[k-2]/'; do
    mutate "$change"
    generate "$tmp/bad"
    compile
    expect_trap "$change"
done
for change in 's/xs\[i+0\]/xs[true]/' 's/xs\[i+0\]/xs[unknown]/' \
    's/xs\[i+0\]/xs[xs]/' 's/xs\[i+0\]/xs[1u128]/' \
    's/xs\[i+0\]/xs[k,i]/' 's/xs\[i+0\]/xs[1.0]/'; do
    mutate "$change"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid source' "$tmp/err" || {
        echo "Invalid index accepted for $change" >&2; exit 1;
    }
done
echo 'Checked indices passed direct and proposed values, nine runtime traps and six rejections.'
