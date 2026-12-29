#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v19.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v19
source=source-archive-v19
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
    printf 'makoto-source-archive/19 archive-coverage-v175 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/inferred
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "array_heads"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
spec fn mark(x: u32) -> bool {
    [0u32; 3].update(1, x).len() == 3
}

pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) == 7;
example value(8) != 9;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn value(x: u8) -> u8 {
    let cap = if x < 10 { x } else { 10 };
    assert cap <= 10;
    let words = [x, cap, x];
    assert words.len() == 3;
    let repeated = [((x / 2) + 1) as u8; 3];
    assert repeated.len() == 3;
    let pieces = [0u8, 0, ((x / 2) + 1) as u8];
    assert pieces.len() == 3;
    x
}
SOURCE
reference bafe09efbf851d59790d9a3d55b937a228bdb36d488b62f900525bd71db19daf \
    05d05bbdc0f192a788e3d4e4af6f344c0051982f826f0a7532454d86b9da9565 16
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 16 .* open 0$' "$work/out"
check 1 source-archive-candidate-v18 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# Preserve literal ranges, element type consistency and size constraints.
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
body=$pkg/src/sample.mkt
spec=$pkg/src/sample.spec.mkt
cp "$body" "$work/valid"
for edit in 's/else { 10 }/else { 256 }/' 's/else { 10 }/else { 10u16 }/' \
    's/\[x, cap, x\]/[x, 256, x]/' 's/\[x, cap, x\]/[x, false, x]/' \
    's/\[0u8, 0,/[0u8, 0u16,/' 's/u8; 3/u8; x/' 's/u8; 3/u8; 65536/'; do
    sed "$edit" "$work/valid" > "$body"
    refused
done
cp "$work/valid" "$body"
mv "$spec" "$work/marked"
sed 's/\[0u32; 3\]/[0u32, 0u8, 0u32]/' "$work/marked" > "$spec"
refused
mv "$work/marked" "$spec"

# Check arithmetic for repeated and individual elements at distinct sites.
sed '/let repeated/s/x \/ 2/x \/ 1/' "$work/valid" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference d2678ecae113028d46355519d1d655edf49f4520f5862634a118d97a60921c49 \
    c1614a89afe1f7ec6ba3c2fe7ad845fac409f5f68ea80733d6b8aa9a64259329 16
incomplete 'sample::value#s9.overflow.1' 16
sed '/let pieces/s/x \/ 2/x \/ 1/' "$work/valid" > "$body"
reference c515bf14a0656ef5a4557897ff416f4f914e4841d521b08865b5b47ca3bde9ad \
    5f69a66aa19b087bbe8b09accbe5795473a97eb70130f3ecde1908dfc36e5bb0 16
incomplete 'sample::value#s14.overflow.1' 16
sed 's/cap <= 10/cap < 10/' "$work/valid" > "$body"
reference 53d9a91c61ffa0f36b570d29b20a13e463c9d2a377563915d8ef75e834d0e71f \
    a9a328cb07cf41c524ec874dd1e8dc60c9d232d8ca8f9d5452eb38117c541a57 16
incomplete 'sample::value#s5.assert.1' 16
sed 's/words.len() == 3/words.len() == 2/' "$work/valid" > "$body"
reference e05e4b041301a17d2fa514f481b7d25a9da3d9759559786b376d01bf15c6c753 \
    bec198487433671b71e121db9827f256eb920c7c9cff1dce41382c2fa75e19c5 16
incomplete 'sample::value#s7.assert.1' 16
echo 'Inferred arrays, fallback literals and rejection controls passed.'
