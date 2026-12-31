#!/bin/sh
# Exercise inline contracts and strict companion postconditions with the
# HTTP date formatter. The source and companion are framed byte for byte.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${AW_DATE_SRC:-"$here/../libraries/actix_web/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-date.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# A caller can supply a prebuilt compiler using compile_checked. Otherwise
# reuse the bounded stdin driver with its entry switched at the call site.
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
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

cp "$here/tests/date.mkt" "$tmp/main.mkt"
cp "$src/aw_date.mkt" "$src/aw_date.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" aw_date > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/program.c"
run dates 0
"$checked" < "$tmp/input" > "$tmp/program.c"
run checked-dates 0
run date-test 0 -DMAKOTO_TEST
cat > "$tmp/expected" <<'END'
Thu, 01 Jan 1970 00:00:00 GMT
Sun, 06 Nov 1994 08:49:37 GMT
Fri, 31 Dec 9999 23:59:59 GMT
Tue, 29 Feb 2000 00:00:00 GMT
END
cmp "$tmp/expected" "$tmp/out"

"$checked" > "$tmp/program.c" <<'MKT'
const TABLE: [u8; 3] = [0x41, 66u8, 67,];
fn head(s: &[u8]) -> u8
    ensures s.len() == 0 ==> result == 0
    ensures s.len() > 0 ==> result == s[0]
{
    if s.len() == 0 { return 0; }
    s[0]
}
fn push(v: &mut Vec<u8>) uses alloc
    requires v.len() == 0
    ensures v.len() == old(v).len() + 1
{
    assert vec_try_reserve(&mut v, 1);
    vec_push(&mut v, TABLE[0]);
}
fn main() uses alloc {
    let mut copy: [u8; 3] = TABLE;
    copy[0] = 99;
    let pairs: [u8; 2] = [copy[0], TABLE[2]];
    assert head(&pairs) == 99 && pairs[1] == 67;
    assert head(&TABLE) == 65 && head(b"") == 0;
    let mut v: Vec<u8> = vec_new();
    push(&mut v);
    assert v[0] == 65;
}
MKT
run tables-and-lengths 0

# The normal entry also checks inline conditions on every return path.
for body in 'requires false {}' 'ensures false {}' 'ensures false { return; }'; do
    printf 'fn failed() %s fn main() { failed(); }\n' "$body" | "$seed" > "$tmp/program.c"
    run "$body" 101
done
for body in 'return 2;' 'if true { return 2; } 1' '2'; do
    printf 'fn f() -> u8 ensures result == 1 { %s } fn main() { let x: u8 = f(); }\n' "$body" | "$checked" > "$tmp/program.c"
    run "$body" 101
done
decl='mod part; fn main() { let x: u8 = part::f(1); }
#file part
pub fn f(n: u8) -> u8 { return n; }
#spec part
pub fn f(n: u8) -> u8'
printf '%s\n' "$decl ensures n > 0 ==> result == 0;" | "$checked" > "$tmp/program.c"
run companion-post 101

reject local "$decl ensures local == 2;"
reject unsupported "$decl ensures result == old(n)[0];"
reject late-requires "$decl ensures result == n requires n > 0;"
reject non-boolean 'fn main() ensures 1 {}'
reject post-in-pre 'fn f() -> u8 requires result == 2 { 2 } fn main() {}'
reject old-in-pre 'fn f(s: &[u8]) requires old(s).len() == 0 {} fn main() {}'
reject body-result 'fn f() -> u8 { result } fn main() {}'
reject unit-result 'fn f() ensures result == 0 {} fn main() {}'
reject impure 'fn f() -> bool { true } fn main() ensures f() {}'
reject table-range 'const T: [u8; 1] = [256]; fn main() {}'
reject table-suffix 'const T: [u8; 1] = [9u32]; fn main() {}'
reject table-length 'const T: [u8; 1] = [1]; fn main() { let t: [u8; 2] = T; }'
reject table-mut 'const T: [u8; 1] = [1]; fn f(s: &mut [u8]) {} fn main() { f(&mut T); }'
reject local-length 'fn main() { let t: [u8; 2] = [1]; }'
echo 'HTTP date formatter, byte arrays and executable contract checks passed'
