#!/bin/sh
# Closed optional arguments cannot capture a local or fabricate a resource.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-argument.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "Optional argument failure ($1)" >&2; exit 1; }
cat > "$tmp/good" <<'MKT'
mod frames;
fn main() {}
#file frames
pub fn consumed(body: Span, step: Option<usize>) -> bool {
    body.start <= body.end && step == Some(body.end)
}
pub fn chosen(x: Option<u8>) -> bool { x == Some(11) }
pub fn yes(x: Option<bool>) -> bool { x == Some(true) }
#spec frames
#[derive(Copy)]
pub struct Span { pub start: usize, pub end: usize }
pub fn consumed(body: Span, step: Option<usize>) -> bool
    ensures result == (body.start <= body.end && step == Some(body.end));
pub fn chosen(x: Option<u8>) -> bool ensures result == (x == Some(11));
pub fn yes(x: Option<bool>) -> bool ensures result == (x == Some(true));
example consumed(Span { start: 0, end: 2 }, Some(2)) == true;
example consumed(Span { start: 0, end: 2 }, None) != true;
example chosen(Some(11u8)) == true;
example chosen(None) == false;
example chosen(Some(255)) != true;
example yes(Some(true)) == true;
example yes(Some(false)) == false;
MKT
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    if cmp -s "$tmp/good" "$tmp/bad"; then fail "missing edit $1"; fi
    if "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then fail "$1"; fi
    count=$((count+1))
}
build() {
    "$tool" < "$1" > "$tmp/out.c"
    set -- -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -o "$tmp/out"
}
for tool in "$1" "$2"; do
    build "$tmp/good"
    "$tmp/out"
    if [ "$tool" = "$1" ]; then continue; fi
    count=0
    reject 's/chosen(Some(11u8))/chosen(Some(256))/'
    reject 's/chosen(Some(11u8))/chosen(Some(11u32))/'
    reject 's/chosen(Some(11u8))/chosen(Some(11, 1))/'
    reject 's/chosen(Some(11u8))/chosen(Some())/'
    reject 's/chosen(Some(11u8))/chosen(Some(true))/'
    reject 's/chosen(Some(11u8))/chosen(Some(x))/'
    reject 's/chosen(Some(11u8))/chosen(11)/'
    reject 's/chosen(Some(11u8))/chosen(None())/'
    reject 's/Some(2))/Some(body.end))/'
    reject 's/yes(Some(true))/yes(Some(1))/'
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 7 ] || fail examples
for edit in 's/chosen(Some(11u8))/chosen(Some(12u8))/' 's/chosen(None) == false/chosen(None) == true/' \
    's/Some(2))/Some(1))/' 's/yes(Some(true))/yes(Some(false))/'
do
    sed "$edit" "$tmp/good" > "$tmp/false"
    if cmp -s "$tmp/good" "$tmp/false"; then fail "missing edit $edit"; fi
    build "$tmp/false"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" -eq 101 ] || fail "$edit"
done
echo "Scalar options passed seven proposals, four traps and $count refusals."

