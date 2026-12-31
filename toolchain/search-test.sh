#!/bin/sh
# Run the original search program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${SEARCH_SRC:-"$here/../examples/search/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-search.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

sh "$here/input.sh" "$src" search > "$tmp/input"
printf '3\nnone\n0\n5\nnone\nfound at 4\n' > "$tmp/expected"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run search 0
    cmp "$tmp/expected" "$tmp/out"
    run search-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]

    # Ordering is required at entry in both modes. Changing the predicate
    # itself tests that its definition, including both binders, is executed.
    for mutation in 's/1, 3, 5, 7/1, 5, 3, 7/' 's/a\[i\] <= a\[j\]/a[i] > a[j]/'; do
        sed "$mutation" "$tmp/input" > "$tmp/changed"
        if cmp -s "$tmp/input" "$tmp/changed"; then exit 1; fi
        "$compiler" < "$tmp/changed" > "$tmp/program.c"
        run "precondition $mutation" 101
        [ ! -s "$tmp/out" ]
    done
done

# Corrupt each result arm and each direction of the narrowing invariant.
for mutation in \
    's/data\[k\] == target/data[k] != target/' \
    's/data\[i\] != target/data[i] == target/' \
    's/data\[i\] < target/data[i] > target/' \
    's/data\[i\] > target/data[i] < target/'
do
    sed "$mutation" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then exit 1; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    run "$mutation" 101
done

"$checked" > "$tmp/program.c" <<'MKT'
fn choose(v: bool) -> Option<i64>
    ensures match result { None => !v, Some(k) => k == i64::MIN, }
{
    if v { return Some(i64::MIN); }
    None
}
fn unpack(a: Option<u8>) -> u8 {
    match a { None => 0, Some(x) => x, }
}
fn some(a: Option<u64>) -> bool {
    match a { Some(_) => true, None => false, }
}
fn called(n: &mut usize) -> Option<usize> {
    n += 1;
    Some(n)
}
fn main() {
    let mut b: Option<bool> = None;
    b = Some(false);
    assert None != b && b == Some(false);
    let c = Some(3u32);
    assert Some(3) == c && c != Some(4);
    assert unpack(Some(255)) == 255 && unpack(None) == 0;
    assert some(Some(u64::MAX)) && !some(None);
    assert choose(true) == Some(i64::MIN) && choose(false) == None;
    let mut n: usize = 0;
    match called(&mut n) {
        Some(k) => { assert k == 1; }
        None => { assert false; }
    }
    assert n == 1;
    match Some(7u8) {
        None => { assert false; }
        Some(k) => { assert k == 7; }
    }
}
MKT
run options 0

# Three dependent endpoints, an empty range and an unrelated predicate
# name guard against accidentally recognizing one particular program.
"$checked" > "$tmp/program.c" <<'MKT'
mod sample;
fn main() {
    let x: [u32; 4] = [5, 6, 7, 8];
    let z: [u32; 0] = [];
    sample::ordered(&x);
    sample::ordered(&z);
}
#file sample
pub fn ordered(a: &[u32]) {}
#spec sample
spec fn monotone(s: Seq<u32>) -> bool {
    forall |p in 0..s.len(), q in p..s.len(), r in q..s.len()| s[p] <= s[q] <= s[r]
}
pub fn ordered(a: &[u32]) requires monotone(a);
MKT
run predicates 0

reject wrong-payload 'fn main() { let x: Option<u8> = Some(1u32); }'
reject too-large 'fn main() { let x: Option<u8> = Some(256); }'
reject wrong-none 'fn main() { let x: u8 = None; }'
reject wrong-some 'fn main() { let x: Option<bool> = Some(0); }'
reject disagreement 'fn main() { let x: Option<bool> = Some(true); let y: Option<u8> = None; assert x == y; }'
reject option-order 'fn main() { let x: Option<u8> = None; assert x < Some(1); }'
reject ambiguous 'fn main() { let x = None; }'
reject owner 'fn main() uses alloc { let x: Option<Vec<u8>> = Some(vec_new()); }'
reject missing 'fn f(a: Option<u8>) -> u8 { match a { Some(k) => k, } } fn main() {}'
reject duplicate 'fn f(a: Option<u8>) -> u8 { match a { None => 0, None => 1, } } fn main() {}'
reject unbound 'fn f(a: Option<u8>) -> u8 { match a { Some(k) => k, None => k, } } fn main() {}'
reject shadow 'fn f(k: Option<u8>) -> u8 { match k { Some(k) => k, None => 0, } } fn main() {}'
reject read-after 'fn f(a: Option<u8>) { match a { Some(k) => {} None => {} } assert k == 1; } fn main() {}'
reject non-option 'fn f(a: u8) { match a { Some(k) => {} None => {} } } fn main() {}'
reject incomplete-post 'fn f() -> Option<u8> ensures match result { None => true, } { None } fn main() {}'
reject wrong-post 'fn f() -> u8 ensures match result { None => true, Some(_) => false, } { 1 } fn main() {}'
reject result-pre 'fn f() -> Option<u8> requires match result { None => true, Some(_) => true, } { None } fn main() {}'
reject duplicate-binder 'fn main() ensures forall |i in 0..1, i in 0..1| true {}'
reject forward-binder 'fn main() ensures forall |i in 0..j, j in 0..1| true {}'
reject spec-runtime 'fn f(s: Seq<u32>) {} fn main() {}'
spec='mod m; fn main() {}
#file m
pub fn f(s: &[u32]) {}
#spec m'
reject undefined "$spec
pub fn f(s: &[u32]) requires missing(s);"
reject recursive "$spec
spec fn p(s: Seq<u32>) -> bool { p(s) }
pub fn f(s: &[u32]) requires p(s);"
reject impure "$spec
spec fn p(s: Seq<u32>) -> bool { f(s) }
pub fn f(s: &[u32]) requires p(s);"
reject duplicate-spec "$spec
spec fn p(s: Seq<u32>) -> bool { false }
spec fn p(s: Seq<u32>) -> bool { true }
pub fn f(s: &[u32]) requires p(s);"
reject wrong-spec "$spec
spec fn p(s: Seq<u32>) -> bool { s.len() }
pub fn f(s: &[u32]) requires p(s);"
echo 'Binary search, scalar options, dependent quantifiers and checked predicates passed'
