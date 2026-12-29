#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v26.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v26
source=source-archive-v26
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
    printf 'makoto-source-archive/26 archive-coverage-v189 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
accepted() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q "^total $1 .* open 0$" "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
pkg=$work/aliases
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "binding_scope"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
type Block = [u8; 3];
const INITIAL: Block = [1u8, 2, 3];


struct Window {
    data: Block,
}

pub fn bumped(x: u8) -> u8 {
    x + 1
}

fn pass(value: Block) -> Block
    ensures result == value
{
    value
}

fn inspect(value: Block) -> u8
    ensures result <= 255
{
    let w = Window { data: value };
    w.data[0]
}

fn local() {
    let item: Block = INITIAL;
    assert item.len() == 3;
}

fn pick(bytes: Block, i: usize, first: bool) -> u8
    requires i < 3
    ensures result <= 255
{
    let value = if first { 1u8 } else { bytes[i] };
    value
}
SOURCE
reference 6f1a012498c759c7d169a1853d3d2dd29458f13193b718c034a49b1bb1f23630 \
    a4b9acce47f0335bd60a15544de93ab293d79c9f1732bd7c46ff9e334761a210 14
accepted 14
check 1 source-archive-candidate-v25 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# Aliases must be private, local and unambiguous. Uses in a value
# position and alias chains remain outside this profile.
body=$pkg/src/sample.mkt
cp "$body" "$work/valid"
for edit in '1p' '1s/type/pub type/' '1s/\[u8; 3\]/Block/' \
    '1s/u8/bool/' '1s/3/65536/' 's/data: Block/data: Unknown/' \
    's/data: value/data: Block/' 's/item/Block/g' \
    's/{ 1u8 }/{ 1u16 }/' 's/{ 1u8 }/{ 256u8 }/'; do
    sed "$edit" "$work/valid" > "$body"
    refused
done

# The type alias is transparent in S0 statements. Its declaration and
# uses still contribute to the source lock.
sed '1d;s/Block/[u8; 3]/g' "$work/valid" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 16e33508285405315a7040fa37a387be50d85bf5b691688a8b9f3c2f23fae91f \
    a4b9acce47f0335bd60a15544de93ab293d79c9f1732bd7c46ff9e334761a210 14
accepted 14
sed '/fn inspect/,/^}/s/ensures result <= 255/ensures result < 255/' "$work/valid" > "$body"
reference 9860b780a9434efa2b437045a7de59c9496da0b834d3ab98f4c846ffe037979f \
    d780ffe5bee4ea796947c07d6f73b160d185a588044b3838ebb0db308303c250 14
incomplete 'sample::inspect#s3.postcondition.1' 14
sed 's/item.len() == 3/item.len() == 2/' "$work/valid" > "$body"
reference a0e0ea409ff6fdf8975ee5c4138eb27b021e0517566d285bb4c9d87e1790af87 \
    0ac790334a2334c8334c09d910391ca3b31c8813afe589a7c8ebec2942304a57 14
incomplete 'sample::local#s1.assert.1' 14
sed 's/w.data\[0\]/w.data[3]/' "$work/valid" > "$body"
reference bfd376ed6f8deaeb69fd761c335831f1e8fedd47e3f624427fc2359ae66e0cc9 \
    4ebd2c5d647eb6f04d399e3a5656d415732af580ce6f07fe90319c87f45d18bc 14
incomplete 'sample::inspect#s1.bounds.1' 14
sed 's/requires i < 3/requires i <= 3/' "$work/valid" > "$body"
reference 59d4712339ce7afb60b09bcf1ee3e131dc7b28cff051def754db6a36ac262d92 \
    e594d56b25780be81476db367080ba41bafb8530f724b894a3b5cb9a8aaabd8c 14
incomplete 'sample::pick#s2.bounds.1' 14

# A sibling can define its own Block. Dropping it must leave that
# module's type unresolved, even when sample's alias remains.
cp "$work/valid" "$body"
sed 's/\["sample"\]/["sample", "sibling"]/' "$pkg/Kamotsu.toml" > "$work/modules"
mv "$work/modules" "$pkg/Kamotsu.toml"
cat > "$pkg/src/sibling.spec.mkt" <<'SOURCE'
pub fn identity(x: u8) -> u8
    ensures result == x;
example identity(3) == 3;
example identity(4) != 5;
SOURCE
cat > "$pkg/src/sibling.mkt" <<'SOURCE'
type Block = [u16; 2];

pub fn identity(x: u8) -> u8 {
    x
}

fn width2(data: Block) -> usize
    ensures result == 2
{
    data.len()
}
SOURCE
reference a2b3b3799a34d92dd469140b220727b9fb5e405493acaa17372cebae52908788 \
    021e864764741b8741108f511198bc348a4970457972dda402475a3885a89fdc 20
accepted 20
sed '1d' "$pkg/src/sibling.mkt" > "$work/leak"
mv "$work/leak" "$pkg/src/sibling.mkt"
refused
echo 'Private array aliases, module scope and rejection controls passed.'
