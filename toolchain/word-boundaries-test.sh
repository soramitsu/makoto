#!/bin/sh
# Keep the element type in proposals even when the runtime uses slots.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-boundaries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/program" <<'MKT'
mod words;
use words::split;
fn main() uses io, alloc {
    let empty: Option<Vec<u32>> = split(b"");
    let answer: Option<Vec<u32>> = split(b"ab");
    let mut values: Vec<u32> = match answer {
        Some(v) => v,
        None => { return; }
    };
    let high = vec_remove(&mut values, 1);
    print_uint(high as u64);
    print_uint(values[0] as u64);
}
#file words
pub fn split(data: &[u8]) -> Option<Vec<u32>> {
    let mut out: Vec<u32> = vec_new();
    let room = vec_try_reserve(&mut out, 2);
    if !room || data.len() < 2 { return None; }
    vec_push(&mut out, 1u32);
    vec_push(&mut out, u32::MAX);
    out[0] = 7u32;
    Some(out)
}
pub fn signed(flag: bool) -> Option<i64> {
    if flag { return Some(i64::MAX); }
    Some(i64::MIN)
}
pub fn first(words: &[u64]) -> u64 {
    if words.len() == 0 { return 0; }
    words[0]
}
#spec words
pub fn split(data: &[u8]) -> Option<Vec<u32>> uses alloc
    ensures match result { Some(v) => v.len() == 2 && v[0] == 7 && v[1] == u32::MAX, None => true, };
example split([1,2]) admits Some([7,u32::MAX]);
example split([]) admits None;
example split([]) forbids Some([7,1]);
pub fn signed(flag: bool) -> Option<i64>
    ensures match result { Some(v) => if flag { v == i64::MAX } else { v == i64::MIN }, None => false, };
example signed(true) == Some(i64::MAX);
example signed(false) == Some(i64::MIN);
pub fn first(words: &[u64]) -> u64
    ensures words.len() > 0 ==> result == words[0];
example first([u64::MAX,u64::MIN]) admits u64::MAX;
example first([u64::MAX;2]) forbids 1;
MKT
link() {
    "$1" < "$2" > "$tmp/program.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/run"
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/tests"
}
change() {
    sed "$1" "$tmp/program" > "$tmp/changed"
    if cmp -s "$tmp/program" "$tmp/changed"; then exit 1; fi
}
reject() {
    change "$2"
    rc=0
    "$1" < "$tmp/changed" > "$tmp/rejected.c" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Unexpected status $rc for $2" >&2; exit 1; fi
}
for compiler in "$seed" "$checked"; do
    link "$compiler" "$tmp/program"
    [ "$("$tmp/run")" = 42949672957 ]
    "$tmp/tests"
    reject "$compiler" 's/vec_push(&mut out, 1u32)/vec_push(\&mut out, 1u64)/'
    reject "$compiler" 's/out\[0\] = 7u32/out[0] = 4294967296/'
    reject "$compiler" 's/let mut values: Vec<u32>/let mut values: Vec<u64>/'
    reject "$compiler" 's/let answer: Option<Vec<u32>>/let answer: Option<Vec<u64>>/'
    reject "$compiler" 's/Some(out)/let copy: Vec<u32> = out; Some(copy)/'
    reject "$compiler" 's/Some(out)/Some(\&out)/'
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 7 ]
reject "$checked" 's/admits Some(\[7,u32::MAX\])/admits Some([7,u64::MAX])/'
reject "$checked" 's/admits Some(\[7,u32::MAX\])/admits Some([7,4294967296])/'
reject "$checked" 's/u64::MAX;2/u32::MAX;2/'
reject "$checked" 's/u64::MAX;2/u64::OTHER;2/'
reject "$checked" 's/== Some(i64::MIN)/== Some(u64::MIN)/'
change 's/admits Some(\[7,u32::MAX\])/admits Some([7,1])/'
link "$checked" "$tmp/changed"
rc=0
"$tmp/tests" > "$tmp/out" 2> "$tmp/err" || rc=$?
test "$rc" = 101
echo 'Checked u32 owners, typed numeric limits and proposal polarity.'
