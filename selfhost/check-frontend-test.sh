#!/bin/sh
# Keep output in the validation pass silent without skipping argument checks.
set -eu
test "$#" = 3
project=$1
validate=$2
checked=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-check-frontend.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=$work/input.mkt
cat > "$src" <<'MKT'
use compiler::compile_checked;
use lex::at;
use number::size;
use tokens::group;
pub fn demo(a: &[u8], i: usize) {
    // print_int(i) and "print_str" in comments are inert.
    if at(&a,i,b"print_str") {
        print_str("abc \"print_uint\" } ;");
    }
    print_uint(size(&a,group(&a,i)) as u64);
    print_bytes(&a[i..a.len()]);
    print_uint(1);
}
MKT
cat > "$work/expected" <<'MKT'
use check_compiler::validate_input;
use lex::at;
use number::size;
use tokens::group;
pub fn demo(a: &[u8], i: usize) {
if at(&a,i,b"print_str") {
print_str("");
}
check_word(size(&a,group(&a,i)) as u64);
check_slice(&a[i..a.len()]);
check_word(1);
}

fn check_word(value: u64) {}

fn check_slice(value: &[u8]) {}

MKT
"$project" "$src" > "$work/result"
cmp "$work/expected" "$work/result"
refuse() {
    printf '%s\n' "fn show() { print_str(\"ok\"); $1 }" > "$src"
    rc=0
    "$project" "$src" > "$work/result" || rc=$?
    test "$rc" = 1 && test ! -s "$work/result" || {
        echo "Expected silent refusal of $1" >&2
        exit 1
    }
}
refuse 'print_str(s);'
refuse 'print_str(b"wrong");'
refuse 'print_str("x", "y");'
refuse 'print_str("x")'
refuse 'print_str("unterminated);'
refuse 'print_int(1);'
refuse 'print_bool(true);'
refuse 'println();'
refuse 'print_unknown();'
echo 'Validated compiler projection and rejected nine unsupported outputs.'

# Match diagnostics on success and failure, including a late refusal
# after the ordinary emitter has already produced a partial C program.
compare() {
    expected=$1
    result=0
    "$checked" < "$src" > "$work/c" 2> "$work/emit.err" || result=$?
    test "$result" = "$expected"
    result=0
    "$validate" < "$src" > "$work/stdout" 2> "$work/check.err" || result=$?
    test "$result" = "$expected"
    test ! -s "$work/stdout"
    cmp "$work/emit.err" "$work/check.err"
}
cat > "$work/valid" <<'MKT'
mod test;
use test::prefix;
fn main() {}

#file test
pub fn prefix(data: &[u8]) -> usize {
    let mut used = 0usize;
    let n = data.len();
    for i in 0usize..n { used = i; }
    if used > data.len() { return 0; }
    used
}

#spec test
pub fn prefix(data: &[u8]) -> usize
    ensures result <= data.len();
example prefix(b"") admits 0;
MKT
cp "$work/valid" "$src"
compare 0
test -s "$work/c"
for edit in 's/let mut used/let used/' 's/let n = data.len();/let n = data.len() as u64;/'; do
    sed "$edit" "$work/valid" > "$src"
    compare 1
    test -s "$work/emit.err"
done
echo 'Matched checked compiler diagnostics without emitting C.'
