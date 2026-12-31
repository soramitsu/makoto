#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v21.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v21
source=source-archive-v21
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
    printf 'makoto-source-archive/21 archive-coverage-v179 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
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
use labels::Pair;
const PRESET: Pair = Pair { code: 7, n: 4 };

pub fn value(code: u8) -> u8
    ensures result == 7;
example value(1) == 7;
example value(8) != 9;

pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn value(code: u8) -> u8 {
    let p = PRESET;
    p.code
}

pub fn bumped(x: u8) -> u8 {
    let at = x;
    let at = 1 + at;
    at
}
SOURCE
cat > "$pkg/src/labels.spec.mkt" <<'SOURCE'
pub struct Pair { pub code: u8, pub n: u8, }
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
reference 3f01af46200ddc9a76de909b5755f58abdaa56345d467a1dc11dae0e705d117a \
    521c097a2dc52f0e9bed997c2ea58bab5937facbfb6320af60485648247963f2 18
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 18 .* open 0$' "$work/out"
check 1 source-archive-candidate-v20 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# A field label can share a parameter name. A constant's value cannot
# depend on that parameter, and imported fields must be public.
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
spec=$pkg/src/sample.spec.mkt
body=$pkg/src/sample.mkt
labels=$pkg/src/labels.spec.mkt
cp "$spec" "$work/valid"
cp "$body" "$work/body"
cp "$labels" "$work/labels"
for edit in 's/code: 7/code: code/' 's/n: 4/n: code/' 's/n: 4/code: 4/' \
    's/code: 7/other: 7/' '1p'; do
    sed "$edit" "$work/valid" > "$spec"
    refused
done
cp "$work/valid" "$spec"
for edit in 's/pub code/code/' 's/pub n:/n:/'; do
    sed "$edit" "$work/labels" > "$labels"
    refused
done
# Check visibility on an imported projection even without a constructor.
sed 's/pub code/code/' "$work/labels" > "$labels"
sed '/^const PRESET/d; /fn value/,/example value(8)/d' "$work/valid" > "$spec"
sed '/fn value/,/^}/d' "$work/body" > "$body"
echo >> "$spec"
printf '\nfn read(p: Pair, code: u8) -> u8\n    ensures result == p.code\n{\n    p.code\n}\n' >> "$body"
refused
cp "$work/labels" "$labels"
cp "$pin" "$work/original"
reference e2bfe03246439d64a0f03eaf3373d5356b708d38f9beb58d6c6f277797e09ad8 \
    b1d41548d70506b2cf426af650be7f989cfc3c1703a851eb794788bacbd823b8 14
"$driver" lock "$pkg" > "$work/public"
check 0 "$candidate" "$pkg" "$work/public"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 14 .* open 0$' "$work/out"
mv "$work/original" "$pin"
cp "$work/valid" "$spec"
for edit in 's/1 + at/256 + at/' 's/1 + at/true + at/'; do
    sed "$edit" "$work/body" > "$body"
    refused
done
cp "$work/body" "$body"

# Stale locks and pins must fail. With fresh independent statement
# identities, changed field values and unchecked addition stay open.
sed 's/code: 7/code: 8/' "$work/valid" > "$spec"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference fce3a1e03e8b4a5bddf9503cd3a8c3905852a32853abf999687d4c31e2d830dc \
    cdb77f578de2e1bf571292f77b777ede3c7d2db623e21f5144fa010f7130bc8d 18
incomplete 'sample::value#s2.postcondition.1' 18
sed 's/requires x <= 254/requires x <= 255/' "$work/valid" > "$spec"
reference d47f95a0c131c80d9f99c0ce796a9d43918aebae14cfb55015807abb8bce4ff2 \
    d0fefa46326949cf9f830f1d3fca404fb93d4866e5c9e5e1f1972c8cde4c6918 18
incomplete 'sample::bumped#s1.overflow.1' 18
cp "$work/valid" "$spec"
sed 's/1 + at/4 * x/' "$work/body" > "$body"
reference bca519006ddea05330d68cf222929b4a27671145c4906e2e89311fadca1182e3 \
    c6c987f1b26c799a06fc1d9e69cb25154a4105ef8188b49fd07a95cf2ce4fcca 18
incomplete 'sample::bumped#s1.overflow.1' 18
grep -Fxq 'open sample::bumped#s2.postcondition.1' "$work/out"
echo 'Scoped field labels, scalar shadowing and rejection controls passed.'
