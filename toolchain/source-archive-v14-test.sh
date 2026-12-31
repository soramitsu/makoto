#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
# The manifest deliberately lists packet before labels.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v14.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v14
source=source-archive-v14
lock=$work/lock
pin=$work/pin
check() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        cat "$work/out" "$work/err" >&2
        echo "Expected $expected, got $rc for $*" >&2
        exit 1
    fi
    if [ "$rc" = 1 ] || [ "$rc" = 2 ] || { [ "$rc" = 3 ] && [ "$1" = "$candidate" ]; }; then
        test ! -s "$work/out"
    fi
}
reference() {
    printf 'makoto-source-archive/14 archive-coverage-v165 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/records
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "implementation_records"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["packet", "labels"]
MANIFEST
cat > "$pkg/src/packet.spec.mkt" <<'SPEC'
pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) == 7;
example value(8) != 9;
SPEC
cat > "$pkg/src/packet.mkt" <<'BODY'
#[derive(Copy)]
struct Slot {
    byte: u8,
    count: usize,
}

fn pack(x: u8) -> Slot
    ensures result.byte == x
    ensures result.count == 1
{
    Slot { byte: x, count: 1 }
}

pub fn value(x: u8) -> u8 {
    let p = pack(x);
    p.byte
}
BODY
cat > "$pkg/src/labels.spec.mkt" <<'SPEC'
pub fn mark(i: u64) -> u64
    ensures result == i;
example mark(1) == 1;
example mark(1) != 0;
SPEC
cat > "$pkg/src/labels.mkt" <<'BODY'
struct Label {
    index: u64,
}

pub fn mark(i: u64) -> u64 {
    let item = Label { index: i };
    item.index
}
BODY
"$driver" lock "$pkg" > "$lock"
reference a22980005e11c8613cf0bb904b99b03942c0943c16de8716a675ba3944b89778 \
    da44ec4a6025346eeeb20d0e12ea69c57f2ae8fa81a83ce8799fe2c373185a5d 12
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 12 .* open 0$' "$work/out"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 source-archive-candidate-v13 "$pkg" "$lock"
check 1 "$source" "$pkg" "$lock"
sed 's/ 12$/ 11/' "$pin" > "$work/wrong"
check 1 "$source" "$pkg" "$work/wrong"

# A sibling import must not grant access to the private record.
mv "$pkg/src/labels.spec.mkt" "$work/old"
{ echo 'use packet::Slot;'; cat "$work/old"; } > "$pkg/src/labels.spec.mkt"
"$driver" lock "$pkg" > "$work/import"
check 1 "$candidate" "$pkg" "$work/import"
mv "$work/old" "$pkg/src/labels.spec.mkt"

# Rebind both identities after changing a private postcondition's value.
sed 's/count: 1 }/count: 2 }/' "$pkg/src/packet.mkt" > "$work/bad"
mv "$work/bad" "$pkg/src/packet.mkt"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference c0b634fd4ec7f1611254f7b498b57137ee14382772fa9039783415c46c96fa57 \
    4a16d594c32010f4e43c511c8b1f089d7d5ba237157d905393d92fcf6aae2046 12
incomplete 'packet::pack#s1.postcondition.2' 12

# Fixed-length option payloads retain every indexed assertion.
pkg=$work/option
mkdir -p "$pkg/src"
sed 's/implementation_records/option_arrays/; s/"packet", "labels"/"packet"/' \
    "$work/records/Kamotsu.toml" > "$pkg/Kamotsu.toml"
cat > "$pkg/src/packet.mkt" <<'BODY'
pub fn some_integer(x: u16) -> Option<u16> { Some(x) }
pub fn some_array(x: u8) -> Option<[u8; 3]> { Some([x, x, 0]) }
BODY
cat > "$pkg/src/packet.spec.mkt" <<'SPEC'
pub fn some_integer(x: u16) -> Option<u16>
    ensures result == Some(x);
pub fn some_array(x: u8) -> Option<[u8; 3]>
    ensures match result { Some(b) => b[2] == x, None => false, };
SPEC
reference 91013a8b1e739c39006fc2d0774ae75b9e417b7e681568915a9bde1f6cf69fe1 \
    7a3ae92405d94caa8573638f47128ddea58ac22afce4cae3a3663aadf53355c3 3
incomplete 'packet::some_array#s2.postcondition.1' 3
echo 'Matched private records and module order. Refused stale pins, private imports and two false claims.'
