#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v20.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v20
source=source-archive-v20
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
    printf 'makoto-source-archive/20 archive-coverage-v177 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/outcomes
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
pub struct Holder { item: labels::Item, }
pub fn value(x: u8) -> u8
    ensures result == x;
example value(7) admits 7;
example value(8) forbids 9;

pub fn hold(data: &mut [u8])
    requires data.len() == 1
    ensures data[0] == old(data)[0];
example hold([1u8] => [1u8]);
example hold([1u8] => [2u8]) forbids ();
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn value(x: u8) -> u8 {
    x
}

pub fn hold(data: &mut [u8]) {}
SOURCE
cat > "$pkg/src/labels.spec.mkt" <<'SOURCE'
pub struct Item { n: u8, }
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
reference 10e24c2a473a5f22bcb04138c4289e424ff3324af5c084a4be0939ad302e4f6b \
    c53d653840237e2b21f38ba05f32139179e43527cdf06b6a2e00641c34bb6de0 19
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 19 .* open 0$' "$work/out"
check 1 source-archive-candidate-v19 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# An admitted unit outcome has no comparator. Reject malformed comparators,
# missing values and qualified field types without a visible definition.
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
spec=$pkg/src/sample.spec.mkt
cp "$spec" "$work/valid"
for edit in 's/) forbids ();/) admits ();/' 's/) forbids ();/) == ();/' \
    's/) forbids ();/) forbids 0;/' 's/value(7) admits 7/value(7)/' \
    's/value(7) admits 7/value(7) permits 7/' 's/labels::Item/missing::Item/' \
    's/labels::Item/labels::Missing/'; do
    sed "$edit" "$work/valid" > "$spec"
    refused
done
cp "$work/valid" "$spec"
mv "$pkg/src/labels.spec.mkt" "$work/declarations"
mv "$pkg/src/labels.mkt" "$work/implementation"
sed '/pub struct Item/d' "$work/declarations" > "$pkg/src/labels.spec.mkt"
cp "$work/implementation" "$pkg/src/labels.mkt"
printf '\nstruct Item { n: u8, }\n' >> "$pkg/src/labels.mkt"
refused
mv "$work/declarations" "$pkg/src/labels.spec.mkt"
mv "$work/implementation" "$pkg/src/labels.mkt"

# A changed comparator or after-state must not reuse the original pin.
sed 's/value(7) admits 7/value(7) admits 6/' "$work/valid" > "$spec"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 6857424b2c764528aedd8f62fbbf8a8a1d994449504679bc2942644c92a6e683 \
    0a829fb8cd46a12221c43306c4f7e87ebad0d570a30268082cdc04cb625623d2 19
incomplete 'sample::@example1#d.example.2' 19
sed 's/value(8) forbids 9/value(8) forbids 8/' "$work/valid" > "$spec"
reference 13680d1bbfd1c58f796e71b2aa82fa464899ef8ad099bbaa4d97a0ff6944d7ca \
    ac6f040ecb47d767be6cbda81753c0d620bc0dd8e0ae475e7271ee90b0ff1d06 19
incomplete 'sample::@example2#d.example.2' 19
sed 's/\[2u8\]) forbids/[1u8]) forbids/' "$work/valid" > "$spec"
reference 845b1261bfab9bb12c81e620693ad84598ab2694ba8f92d45c2bc3f9bc28e3f5 \
    bac7a822864d95297fce381351709f24f98e4002dfcf820f59aa6610d50cc920 19
incomplete 'sample::@example4#d.example.3' 19
echo 'Qualified fields, example outcomes and rejection controls passed.'
