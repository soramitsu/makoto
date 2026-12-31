#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ranges-v22.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v22
source=source-model-v22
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
    printf 'makoto-source-model/22 archive-coverage-v206 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/ranges
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "view"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["view"]
SOURCE
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn width(bytes: &[u8]) -> usize
    ensures result == bytes.len();

example width([1, 2]) == 2;
example width([]) != 2;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn width(bytes: &[u8]) -> usize {
    for i in 0..bytes.len()
        invariant i <= bytes.len()
    {
        let b: u8 = bytes[i];
    }
    bytes.len()
}
SOURCE
reference 180427370b5422de16ca114dbb9972294686e4dc3b1b7d216b898e1be50b327f \
    dc7dab2879f69d2450700563b50d63228059ec056600629255c09cefb1b4258e 12
accepted 12
check 1 source-model-candidate-v21 "$pkg" "$lock"
cp "$body" "$work/valid"
for edit in 's/0\.\./0..=/' \
    's/0\.\./1../' \
    's/0\.\.bytes.len()/0..unknown/' \
    's/let b: u8 = bytes\[i\]/i += 1/' \
    's/    bytes.len()$/    i/'; do
    sed "$edit" "$work/valid" > "$body"
    refused
done
sed 's/i <= bytes.len()/i < bytes.len()/' "$work/valid" > "$body"
check 1 "$source" "$pkg" "$pin"
reference c5d3bd6e9961e5879954504e6b40458e2daf1ae023ce5bfd52c8f6584816abe4 \
    3bc8fb03287470eb2fe18e455b49d9dc519c14b428517fc59fd134de9943eaf0 12
incomplete 'view::width#s4.invariant_entry.2' 12
sed 's/    bytes.len()$/    0/' "$work/valid" > "$body"
reference 12a10999935db0906c65858b6b7d4c7e3824d4aa257af2db4fdbfa2baee7fd05 \
    083d79a985b6cd4b42d2e61263fb233b30027c69bfb66d2be32619fe4fe39616 12
incomplete 'view::width#s11.postcondition.1' 12
# Although the proof carrier is Int for both types, the source
# requires an explicit conversion between usize and u64.
cp "$work/valid" "$body"
cat >> "$pkg/src/view.spec.mkt" <<'SOURCE'

#[derive(Copy)]
pub enum Mistake { Long, }
SOURCE
cat >> "$body" <<'SOURCE'

fn finish(base: usize, extra: u64) -> Result<usize, Mistake>
    ensures match result { Ok(n) => n >= base, Err(_) => true, }
{
    let stop: usize = base + (extra as usize);
    Ok(stop)
}
SOURCE
reference d7edfe205184d6918780b3fe299f4a35b4421be6f1e411ca68fdc5d167aef249 \
    7ed18f063e90cc091f9f44faddcb1a32e05481b2e7d7520445030f8dd9099f54 15
incomplete 'view::finish#s1.overflow.1' 15
cp "$body" "$work/sum"
for edit in 's/(extra as usize)/extra/' \
    's/(extra as usize)/(extra as u64)/' \
    's/stop: usize/stop: u64/' \
    's/let stop: usize = base/let saved: u64 = base; let stop: usize = saved/' \
    's/let b: u8 = bytes\[i\];/let bad: u64 = i;/' \
    's/let b: u8 = bytes\[i\];/let bad: usize = (i + 3) - 1u64;/' \
    's/let b: u8 = bytes\[i\];/let bad: bool = i < 3u64;/' \
    's/let b: u8 = bytes\[i\];/let mut n: usize = 0; let x: u64 = 1; n += x;/' \
    's/let b: u8 = bytes\[i\];/let x: u64 = 1; let n: Option<usize> = Some(x);/' \
    's/let b: u8 = bytes\[i\];/let x: u64 = 1; let n: usize = if i == 0 { i } else { x };/' \
    's/pub fn width/const STEP: u64 = 1; pub fn width/;s/let b: u8 = bytes\[i\];/let n: usize = STEP;/' \
    's/bytes\[i\]/bytes[0u64]/'; do
    sed "$edit" "$work/sum" > "$body"
    refused
done
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn width(bytes: &mut [u8]) -> usize
    ensures result == bytes.len() && bytes.len() == old(bytes).len();

example width([1, 2] => [0, 0]) == 2;
example width([] => []) != 2;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn width(bytes: &mut [u8]) -> usize {
    for i in 0..bytes.len()
        invariant bytes.len() == old(bytes).len()
    {
        bytes[i] = 0;
    }
    bytes.len()
}
SOURCE
reference 07745ba5d55310150e113c7e3134740fd7a4615fdce283c444204f5396bd685d \
    06b5139f91475ef2577f78adf157d069cd03e321d1688a0697cbc087d30a9a1e 12
accepted 12
sed 's/bytes\[i\] =/bytes[i + 1] =/' "$body" > "$work/bad"
cp "$work/bad" "$body"
reference 5391593ee84039416c7ead2441cc5444f6d50ff0cd0e7dc17402ded22d52d37b \
    abfa5bcc84b5827895298b193a9684411199969302672b40242d98c596a154c9 13
incomplete 'view::width#s10.bounds.1' 13

# Signed widening must retain the full i128 bounds, even when the
# proof profile cannot yet establish all the resulting goals.
pkg=$work/wide
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "ciborium"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["cbor"]
SOURCE
cat > "$pkg/src/cbor.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Item {
    pub major: u8,
    pub info: u8,
    pub arg: u64,
    pub start: usize,
    pub body: usize,
    pub end: usize,
}

pub fn integer(it: Item) -> Option<i128>
    ensures match result {
        Some(v) => (it.major == 0 && v == it.arg) || (it.major == 1 && v == -2 - it.arg),
        None => it.major > 1,
    };

example integer(Item { major: 1, info: 0, arg: 0, start: 0, body: 1, end: 1 }) == Some(-1);
example integer(Item { major: 1, info: 0, arg: 0, start: 0, body: 1, end: 1 }) != Some(0);
SOURCE
cat > "$pkg/src/cbor.mkt" <<'SOURCE'
pub fn integer(it: Item) -> Option<i128> {
    if it.major == 0 {
        return Some(it.arg as i128);
    }
    if it.major == 1 {
        return Some(-1 - (it.arg as i128));
    }
    None
}

SOURCE
reference 0b3acd9ce1a6bf08098d062ca46b4ef177bd6149d30a103a298e63db591aa882 \
    fbf0e31b8a6da24859d26e0c3f9360c283215052ce0efae287d2cb28d2ac317e 10
incomplete 'cbor::integer#s14.postcondition.1' 10
sed 's/Some(it.arg as i128)/Some(it.arg)/' "$pkg/src/cbor.mkt" > "$work/bad"
cp "$work/bad" "$pkg/src/cbor.mkt"
refused
cat > "$pkg/src/cbor.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Item {
    pub major: u8,
    pub info: u8,
    pub arg: u64,
    pub start: usize,
    pub body: usize,
    pub end: usize,
}

pub fn boolean(it: Item) -> Option<bool>
    ensures it.major == 7 && it.info == 20 ==> result == Some(false)
    ensures it.major == 7 && it.info == 21 ==> result == Some(false)
    ensures !(it.major == 7 && (it.info == 20 || it.info == 21)) ==> result == None;

example boolean(Item { major: 7, info: 21, arg: 21, start: 0, body: 1, end: 1 }) == Some(true);
example boolean(Item { major: 7, info: 21, arg: 21, start: 0, body: 1, end: 1 }) != Some(false);
SOURCE
cat > "$pkg/src/cbor.mkt" <<'SOURCE'
pub fn boolean(it: Item) -> Option<bool> {
    if it.major == 7 && it.info == 20 {
        return Some(false);
    }
    if it.major == 7 && it.info == 21 {
        return Some(true);
    }
    None
}

SOURCE
reference 2dfccb85a1ec079f417593b6122f2dc6e96f865cfa299bc734e28d5bdadb792c \
    82838ccced71011363b9837bd889500dfcf70501a6fd60e00109777fad4f745b 13
incomplete 'cbor::boolean#s19.postcondition.2' 13
sed 's/Some(true)/Some(1)/' "$pkg/src/cbor.mkt" > "$work/bad"
cp "$work/bad" "$pkg/src/cbor.mkt"
refused
echo 'Range loop, signed widening and Boolean option checks passed.'
