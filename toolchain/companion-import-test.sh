#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-companion-import.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Companion import failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
mod earlier; mod chosen; mod consumer;
fn main() uses io { let n: u64 = consumer::value(); print_uint(n); }
#file earlier
fn get(x: u8) -> u8 { x }
pub fn dummy() -> u8 { get(8) }
#file chosen
pub fn get(a: u64, b: u64) -> u64 { a + b }
#file consumer
pub fn value() -> u64 { get(3,4) }
#spec earlier
pub fn dummy() -> u8;
#spec chosen
pub fn get(a: u64, b: u64) -> u64 ensures result == a + b;
#spec consumer
use chosen::get;
pub fn value() -> u64 ensures result == 7;
MKT
# The unimported declaration now has an identical public signature.
# A wrong choice still type checks and produces a different answer.
sed -e 's/^fn get(x: u8) -> u8 { x }$/pub fn get(a: u64, b: u64) -> u64 { a * b }/' \
    -e 's/{ get(8) }/{ 8 }/' \
    -e 's/^pub fn dummy() -> u8;$/pub fn dummy() -> u8; pub fn get(a: u64, b: u64) -> u64;/' "$tmp/main" > "$tmp/same"
sed -e 's/use chosen::get;/use earlier::get;/' -e 's/== 7/== 12/' "$tmp/same" > "$tmp/first"
sed -e '/^use chosen::get;/d' -e 's/^#file consumer$/#file consumer use chosen::get;/' "$tmp/same" > "$tmp/direct"
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    for file in main same first direct; do
        expected=7
        if [ "$file" = first ]; then expected=12; fi
        "$tool" < "$tmp/$file" > "$tmp/client.c" || fail "compile $file"
        link
        [ "$("$tmp/client")" = "$expected" ] || fail "selected $file"
    done
done
sed 's/result == a + b/result == a * b/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed imported postcondition"
n=0
reject() {
    sed "$2" "$tmp/${3:-main}" > "$tmp/bad"
    if cmp -s "$tmp/${3:-main}" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject hidden 's/use chosen::get;/use earlier::get;/'
reject missing 's/use chosen::get;/use unknown::get;/'
reject self 's/use chosen::get;/use consumer::get;/'
reject no-import '/^use chosen::get;/d' same
reject duplicate 's/use chosen::get;/use chosen::get; use chosen::get;/'
reject conflict 's/use chosen::get;/use chosen::get; use earlier::get;/' same
reject both 's/^#file consumer$/#file consumer use earlier::get;/' same
reject arity 's/get(3,4)/get(3)/'
reject type 's/get(3,4)/get(3u8,4)/'
reject qualifier 's/get(3,4)/earlier::get(3,4)/'
reject private 's/^pub fn get(a: u64, b: u64) -> u64 { a + b }$/fn get(a: u64, b: u64) -> u64 { a + b }/'
echo "Companion imports passed both modes, four routes, one checked trap and $n refusals."
