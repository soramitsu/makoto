#!/bin/sh
# A private alias names the same structural pair as its declaration.
# A companion may supply it for the matching implementation.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-name.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
mod first;
mod second;
fn main() {
    let a = first::item(8);
    assert a.0 == 8 && a.1;
    let x = first::take(a);
    assert x == 8;
    let other = second::item(9);
    assert other.0 == 9 && other.1 == 3;
    let maybe = first::wrap(7);
    match maybe { Some(v) => { assert v.0 == 7; }, None => { assert false; } }
}
#file first
pub fn item(n: u8) -> Entry { (n, true) }
pub fn take(x: Entry) -> u8 { x.0 }
pub fn wrap(n: u8) -> Option<Entry> { Some(item(n)) }
#file second
type Entry = (usize, u32);
pub fn item(n: usize) -> Entry { (n, 3u32) }
#spec first
type Entry = (u8, bool);
pub fn item(n: u8) -> Entry ensures result.0 == n && result.1;
pub fn take(x: Entry) -> u8;
pub fn wrap(n: u8) -> Option<Entry>;
#spec second
pub fn item(n: usize) -> Entry;
EOF
refuse() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected compiler status $code for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse '/type Entry = (u8, bool);/d'
    refuse '/type Entry = (usize, u32);/d'
    refuse 's/type Entry = (u8, bool);/pub type Entry = (u8, bool);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, bool); type Entry = (u8, bool);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, bool); type Entry = (u32, bool);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, Entry);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (\&[u8], bool);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, bool, u8);/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, bool)/'
    refuse 's/type Entry = (u8, bool);/type Entry = (u8, u32);/'
    refuse 's/Option<Entry>/Option<Missing>/g'
    refuse 's/let a = first::item(8);/let a: Entry = first::item(8);/'
    refuse 's/let a = first::item(8);/let a: first::Entry = first::item(8);/'
    refuse 's/first::take(a)/first::take(second::item(8))/'
    refuse 's/Some(item(n))/Some(second::item(8))/'
    refuse 's/(n, 3u32)/(n, true)/'
done
echo 'Module and companion pair aliases passed, including Option payloads and 16 refusals.'
