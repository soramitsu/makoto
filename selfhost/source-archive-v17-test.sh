#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v17.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v17
source=source-archive-v17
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
    printf 'makoto-source-archive/17 archive-coverage-v171 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/imports
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "companion_imports"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample", "labels"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) == 7;
example value(8) != 9;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
use labels::Shade;

fn pick(tone: Shade, x: u8) -> u8
    ensures result == x
{
    x
}

pub fn value(x: u8) -> u8 {
    pick(Shade::Light, x)
}
SOURCE
cat > "$pkg/src/labels.spec.mkt" <<'SOURCE'
pub enum Shade { Light, Dark, }
pub fn mark(x: u8) -> u8
    ensures result == x;
example mark(5) == 5;
example mark(6) != 7;
SOURCE
cat > "$pkg/src/labels.mkt" <<'SOURCE'
pub fn mark(x: u8) -> u8 {
    x
}
SOURCE
reference 4d0f164e36d23405a5962bfff9c4d629e95938875119b5eff78d25e70e569c61 \
    ae4a2f7c0e15e0d6a88d624f89f0815322d1faf11840c483eda078c8fb199efe 11
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 11 .* open 0$' "$work/out"
check 1 source-archive-candidate-v16 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# Malformed declarations still fail under a freshly computed source lock.
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
body=$pkg/src/sample.mkt
spec=$pkg/src/sample.spec.mkt
cp "$body" "$work/body"
for edit in '/use labels::Shade;/d' 's/labels::Shade/unknown::Shade/' \
    '/use labels::Shade;/p' 's/pick(/Shade(/g'; do
    sed "$edit" "$work/body" > "$body"
    refused
done
cp "$work/body" "$body"
cp "$spec" "$work/spec"
{ echo 'use labels::Shade;'; cat "$work/spec"; } > "$spec"
refused
mv "$work/spec" "$spec"
cp "$pkg/src/labels.mkt" "$work/labels"
echo 'struct Private { number: u8, }' >> "$pkg/src/labels.mkt"
{ echo 'use labels::Private;'; cat "$work/body"; } > "$body"
refused
mv "$work/labels" "$pkg/src/labels.mkt"

# A real source change invalidates the pin and leaves a specific obligation open.
sed 's/^    x$/    0/' "$work/body" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 30433963f64191c4aa112d8c089f2f6d9e48dd1f7ce750eacab95df8dd84494c \
    43fa1c5e10489c10ac93036217b4a0b10572a51b605e0570a39621c6e84a6a52 11
incomplete 'sample::pick#s0.postcondition.1' 11

# Both providers define Shade. The explicit import selects the owner.
sed 's/"sample", "labels"/"sample", "before", "labels"/' "$pkg/Kamotsu.toml" > "$work/manifest"
mv "$work/manifest" "$pkg/Kamotsu.toml"
sed 's/Light, Dark/Thin, Bold/;s/mark/width/g' "$pkg/src/labels.spec.mkt" > "$pkg/src/before.spec.mkt"
sed 's/mark/width/g' "$pkg/src/labels.mkt" > "$pkg/src/before.mkt"
cp "$work/body" "$body"
resolved() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q '^total 16 .* open 0$' "$work/out"
}
reference 90a96884250d882aea70e40c147e9d20d829725ec97a84b093508dd9d19a7740 \
    69773941802be77492bc4bbc95fd566f1bc007804f9119c146c846b47745be12 16
resolved
{ echo 'use before::Shade;'; cat "$work/body"; } > "$body"
refused
sed 's/labels::Shade/before::Shade/' "$work/body" > "$body"
refused
sed 's/labels::Shade/before::Shade/;s/Shade::Light/Shade::Thin/' "$work/body" > "$body"
check 1 "$source" "$pkg" "$pin"
reference ad611978c0c961436a2dd6133bad7a378297f263ce8b6714060106c052ac8806 \
    8f2cccf1a377d26a90081df652903f0a240b7f8406918d4c58611971e56e4551 16
resolved
echo 'Companion imports and rejection controls passed.'
