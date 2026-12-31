#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mutable-bytes.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Mutable literal check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)]
struct Header { height: u64, view: u64 }
fn first(value: Option<Header>) -> bool {
    let ok = match value {
        Some(h) => h.height == 1 && h.view == 3,
        None => false,
    };
    return ok;
}
fn change(bytes: &mut [u8; 4]) {
    bytes[0] = 7;
    bytes[1] = 255;
}
fn expected() -> Option<[u8;4]> {
    Some(b"\xE9\0A\n")
}
fn main() {
    assert first(Some(Header {height: 1, view: 3}));
    assert !first(None);
    let mut word = b"\xE9\0A\n";
    let raw = b"\xE9\0A\n";
    let fixed: [u8; 4] = b"\xE9\0A\n";
    assert word.len() == 4 && word[0] == 233 && word[1] == 0;
    assert expected() == Some(raw);
    assert expected() == Some(word);
    assert expected() == Some(fixed);
    change(&mut word);
    word[2] = 3;
    assert word[0] == 7 && word[1] == 255 && word[2] == 3 && word[3] == 10;
    assert raw[0] == 233 && raw[1] == 0;
    assert expected() != Some(word);
    let mut empty = b"";
    assert empty.len() == 0;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/word\[2\] = 3/word[4] = 3/'
trap_bad 's/assert empty.len() == 0;/empty[0] = 1;/'
reject 's/let mut word/let word/'
reject 's/let mut word/let mut word: \&[u8]/'
reject 's/change(\&mut word)/change(\&mut raw)/'
reject 's/change(\&mut word)/change(\&mut fixed)/'
reject 's/change(\&mut word)/change(\&mut b"abcd")/'
reject 's/let fixed: \[u8; 4\]/let fixed: [u8; 5]/'
reject 's/let fixed: \[u8; 4\]/let fixed: [u16; 4]/'
reject 's/bytes: \&mut \[u8; 4\]/bytes: \&mut [u8; 3]/'
reject 's/let mut empty = b"";/let mut empty = b""; assert expected() == Some(empty);/'
reject 's/Some(raw)/Some(b"abc")/'
reject 's/Some(word)/Some(b"abcde")/'
reject 's/let raw = b"[^"]*"/let raw = b"abc"/'
reject 's/h.height == 1/h.missing == 1/'
reject 's/h.view == 3/h.view == true/'
reject 's/None => false,/None => 0,/'
echo 'Mutable byte literals, fixed copies, match comparisons, two runtime traps and 15 refusals passed.'
