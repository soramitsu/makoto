#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-byte-field.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Borrowed byte row failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
cat > "$tmp/runtime" <<'MKT'
struct Header { fields: Vec<Vec<u8>>, next: usize }
fn one(text: &[u8]) -> bool {
    text.len() == 1 && text[0] == 97
}
fn read(header: &Header, i: usize) -> bool {
    one(&header.fields[i])
}
fn make() -> Option<Header> uses alloc {
    let mut fields: Vec<Vec<u8>> = vec_new();
    let mut text: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut text, 1) { return None; }
    vec_push(&mut text, 97u8);
    if !vec_try_reserve(&mut fields, 2) { return None; }
    vec_push(&mut fields, text);
    vec_push(&mut fields, vec_new());
    let header = Header { fields: fields, next: 2 };
    Some(header)
}
fn probe(i: usize) -> Option<bool> uses alloc {
    let header = make()?;
    let found = read(&header, i);
    Some(found)
}
fn main() uses alloc {
    let ok = match probe(0) { Some(value) => value, None => false, };
    let absent = match probe(1) { Some(value) => value, None => true, };
    assert ok && !absent;
}
MKT
cat > "$tmp/proposals" <<'MKT'
mod rows;
fn main() {}
#file rows
fn one(text: &[u8]) -> bool {
    text.len() == 1 && text[0] == 97
}
pub fn first(header: &Header) -> bool {
    if header.fields.len() == 0 { return false; }
    one(&header.fields[0])
}
pub fn make(doc: &[u8]) -> Option<Header> { None }
#spec rows
pub struct Header { pub fields: Vec<Vec<u8>>, pub next: usize }
pub fn first(header: &Header) -> bool
    ensures result ==> header.fields.len() > 0;
example first(Header { fields: [[97],[]], next: 2 }) == true;
example first(Header { fields: [[],[97]], next: 2 }) == false;
example first(Header { fields: [], next: 0 }) != true;
pub fn make(doc: &[u8]) -> Option<Header> uses alloc
    ensures match result { Some(header) => header.fields.len() > 0, None => true, };
example make(b"a") admits Some(Header { fields: [[97,98],[]], next: 2 });
example make(b"") admits Some(Header { fields: [[]], next: 1 });
example make(b"") forbids Some(Header { fields: [], next: 0 });
MKT
for tool in "$seed" "$checked"; do
    cp "$tmp/runtime" "$tmp/source"
    build "$tmp/source"
    "$tmp/out"
    reject 's/one(\&header.fields\[i\])/one(\&mut header.fields[i])/'
    reject 's/one(\&header.fields\[i\])/one(header.fields[i])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[false])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.missing[i])/'
    reject 's/one(\&header.fields\[i\])/let moved = header.fields[i]; one(\&moved)/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[i..i])/'
    reject 's/read(header: \&Header/read(header: \&mut Header/'
    trap_bad 's/probe(1)/probe(2)/'
    cp "$tmp/proposals" "$tmp/source"
    "$tool" < "$tmp/source" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -ge 3 ] || fail 'proposal count'
reject 's/\[97,98\]/[256]/'
reject 's/\[97,98\]/[true]/'
reject 's/\[97,98\]/[doc]/'
reject 's/\[97,98\]/97/'
reject 's/\[97,98\]/[[97]]/'
mutate 's/forbids Some(Header/admits Some(Header/'
"$tool" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] || fail "status $rc for false proposal"
grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'runtime diagnostic'
printf 'Nested byte-row fields, loans, bounds and proposal checks passed.\n'
