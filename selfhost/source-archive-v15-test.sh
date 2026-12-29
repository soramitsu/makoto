#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v15.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v15
source=source-archive-v15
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
    printf 'makoto-source-archive/15 archive-coverage-v167 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/lemmas
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "archive_lemmas"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn marker(x: u8) -> u8 { proof { if x > 0 { previous(x as int); } } x }
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
spec fn guarded(n: int, a: bool, b: bool) -> int
    requires 0 <= n
    decreases n
{
    if n > 0 {
        let signed = if 0 <= n < 3 < 4 { -n } else { n };
        signed + guarded(n - 1, a != b, b || a)
    } else { 0 }
}

pub fn marker(x: u8) -> u8 ensures result == x;
example marker(1) == 1;
example marker(2) != 3;
SOURCE
cat > "$pkg/src/sample.proof.mkt" <<'SOURCE'
lemma ordered(n: int)
    requires 0 <= n
    ensures n >= 0
    ensures n >= -1
{
    assert n >= 0;
    if n > 0 { assert n >= 1; }
}

lemma bounded(n: int)
    requires 0 <= n
    ensures forall |i in 0..n| i < n
{
    assert forall |j in 0..n| j < n by {
        if j < n - 1 {
            assert j < n;
        } else {
            assert j == n - 1;
        }
    };
}

lemma previous(n: int)
    requires n >= 0
    ensures n + 1 > n
{}

lemma caller(n: int)
    requires n >= 0
    ensures n + 1 > n
{
    previous(n);
}
SOURCE
reference 047583533043b1a3673fd7ea1957148990deb4e0e3e6b3f94c766656a41f40e1 \
    2b6aadf7b555b29d9c7f0e6e838e10dd3e4b581d957f8e3d247fada115cda1d1 19
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 19 .* open 0$' "$work/out"
check 1 source-archive-candidate-v14 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"
spec=$pkg/src/sample.spec.mkt
lemmas=$pkg/src/sample.proof.mkt
cp "$lemmas" "$work/original"
cp "$spec" "$work/spec"
# Keep the bounded chain grammar and refuse a missing lemma, an
# undecreasing recursive call and an already-bound variable.
reject() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
sed 's/n < 3 < 4/n < 3 < 4 < 5/' "$work/spec" > "$spec"
reject
mv "$work/spec" "$spec"
sed 's/    previous(n);/    missing(n);/' "$work/original" > "$lemmas"
reject
sed 's/    previous(n);/    caller(n);/' "$work/original" > "$lemmas"
reject
sed 's/|j in 0\.\.n|/|n in 0..n|/' "$work/original" > "$lemmas"
reject
# Change a proof branch, then a lemma precondition at a call site.
sed 's/assert j == n - 1;/assert j == n;/' "$work/original" > "$lemmas"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference ef7fefc911b7f7b9af5d2e38c09af3b83359f51c0a7a2b7fcc56f0abc9cb0214 \
    5f454ac04e53531d6ec82b43c440f083e0b0fcdad2c392a30b3ba5fd0eedcee3 19
incomplete 'sample::bounded#s3.assert.1' 19
sed 's/    previous(n);/    previous(n - 1);/' "$work/original" > "$lemmas"
reference 9fdbd614d6f19ef5d7ed14f76fe47f7b2d370b1299d60b115521c310b9097092 \
    c4dc44e81f4d18f8809a666ef338ecf0efb5b1ba6677be8a0579654712cab607 19
incomplete 'sample::caller#s0.precondition.1' 19
echo 'Matched recursive controls and lemma claims. Refused missing proofs and two false source changes.'
