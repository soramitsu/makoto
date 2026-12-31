#!/bin/sh
# A local record retains ownership of both its row vector and each byte buffer.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-row.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Header { fields: Vec<Vec<u8>>, next: usize }
fn one(text: &[u8]) -> Option<u8> {
    if text.len() == 0 { return None; }
    Some(text[0])
}
fn ok(text: &[u8], wanted: usize) -> bool {
    text.len() == wanted
}
fn make() -> Option<Header> uses alloc {
    let mut fields: Vec<Vec<u8>> = vec_new();
    let mut text: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut text,1) { return None; }
    vec_push(&mut text,97u8);
    if !vec_try_reserve(&mut fields,2) { return None; }
    vec_push(&mut fields,text);
    vec_push(&mut fields,vec_new());
    let header = Header { fields: fields, next: 2 };
    Some(header)
}
fn probe(i: usize) -> Option<u8> uses alloc {
    let header = make()?;
    let first = one(&header.fields[0])?;
    if first != 97 || !ok(&header.fields[1],0) { return None; }
    if header.fields[0].len() != 1 || header.fields[1usize].len() != 0 { return None; }
    if header.fields[i].len() > 1 { return None; }
    let code = one(&header.fields[i])?;
    if !ok(&header.fields[0],1) || header.next != 2 { return None; }
    Some(code)
}
fn main() uses alloc {
    assert probe(0) == Some(97);
    assert probe(1) == None;
}
MKT
build() {
    "$tool" < "$1" > "$tmp/program.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/run"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected bounds trap for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    reject 's/one(\&header.fields\[i\])/one(header.fields[i])/'
    reject 's/one(\&header.fields\[i\])/one(\&mut header.fields[i])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.next[i])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.missing[i])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[false])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[1u64])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[-1])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[18446744073709551616])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[i..i])/'
    reject 's/one(\&header.fields\[i\])/one(\&header.fields[header.next])/'
    reject 's/ok(\&header.fields\[1\],0)/ok(\&header.fields[1],header.next)/'
    reject 's/let code =/let held = \&header.fields[0]; let code =/'
    reject 's/let code =/let moved = header.fields[i]; let code =/'
    reject 's/let code =/header.fields[i][0] = 98; let code =/'
    reject 's/fields\[i\].len()/fields[1u8].len()/'
    reject 's/fields\[i\].len()/fields[false].len()/'
    reject 's/fields\[i\].len()/fields[i].len(0)/'
    reject 's/let header = make()/let mut header = make()/'
    trap_bad 's/one(\&header.fields\[i\])/one(\&header.fields[2])/'
    trap_bad 's/probe(1)/probe(2)/'
    trap_bad 's/fields\[0\].len()/fields[18446744073709551615].len()/'
done
echo 'Local byte-row loans, lengths, 18 refusals and 3 bounds traps passed.'

