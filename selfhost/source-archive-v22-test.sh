#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v22.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v22
source=source-archive-v22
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
    printf 'makoto-source-archive/22 archive-coverage-v181 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/scope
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
body=$pkg/src/sample.mkt
spec=$pkg/src/sample.spec.mkt
prefix() {
    echo 'pub fn bumped(x: u8) -> u8 {'
    echo "    let $2 = x;"
    i=1
    while [ "$i" -le "$1" ]; do
        printf '    let step%s = x;\n' "$i"
        i=$((i+1))
    done
}
suffix() {
    echo '    let first = first + 1;'
    echo '    first'
    echo '}'
}
accept() {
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

# A nested let with an outer name leaves the outer value unchanged.
prefix 130 first > "$body"
cat >> "$body" <<'SOURCE'
    let mut i = 0u8;
    while i < 1
        invariant i <= 1
        decreases 1 - i
    {
        let first = first + 1;
        assert first == x + 1;
        i += 1;
    }
SOURCE
suffix >> "$body"
reference 5b7ae9958e9f28185e30027290c1dbbae913b43d26180c6581a656688a012731 \
    0a6a391932d88b3767339455fb93bb815c446c981d84683ec66441fd50b1df4e 14
accept 14
check 1 source-archive-candidate-v21 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"

# A real assignment followed by the same shadow must update the loop input.
prefix 130 'mut first' > "$body"
cat >> "$body" <<'SOURCE'
    let mut i = 0u8;
    while i < 1
        invariant i <= 1
        invariant first == x
        decreases 1 - i
    {
        first = x;
        let first = first + 1;
        assert first == x + 1;
        i += 1;
    }
    first + 1
}
SOURCE
reference 4ec42c32b85792f6cf784eb7730f5ba7625adbae3321f397be52075fe7e70b92 \
    967ae56c903ce7858c06c6e611707cbdb935e1ae67ffa791d6e809835ce4c086 16
accept 16
{ prefix 130 first; suffix; } > "$body"
reference 234fada6d3827f6a0411286d5737dcfc3e256acd241f0fba46db05fd79a40d57 \
    2d01937599f3fcfd6a5ca4ec8b6ec4cc30cfd256d620eb39232f019e24c53b1b 8
accept 8
cp "$body" "$work/valid"
sed 's/let first = x;/let first = 0u8;/' "$work/valid" > "$body"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 9051d746b005261f7fb0bab3dd5c49206ad442da4cb359861c799407a8d41294 \
    046717009f0a584a84a403b7a5e44a8fe9327c52b53a0f3ada5c1b4e15db8601 8
incomplete 'sample::bumped#s132.postcondition.1' 8
cp "$work/valid" "$body"
cp "$spec" "$work/spec"
sed 's/x <= 254/x <= 255/' "$work/spec" > "$spec"
reference d4601979f45c71fcbf78c162aaaa304d2e63bacad92b2716b69d77c6c39c7bbf \
    da78488f2a27fffeaf660cd64edd0afbf29fbfdc79a7158ec21570bd417df3ab 8
incomplete 'sample::bumped#s131.overflow.1' 8
cp "$work/spec" "$spec"

# Nested frames cannot recycle slots from their enclosing block.
prefix 121 first > "$body"
cat >> "$body" <<'SOURCE'
    if x > 1 {
        let scoped = x;
        let extra = scoped;
        let more = extra;
        assert extra == x;
    }
SOURCE
suffix >> "$body"
refused

# Every local is used after the next declaration.
prefix 123 first > "$body"
echo '    let extra = x;' >> "$body"
i=1
while [ "$i" -le 123 ]; do
    printf '    assert step%s == x;\n' "$i" >> "$body"
    i=$((i+1))
done
suffix >> "$body"
refused
echo 'Long blocks, loop shadowing and capacity controls passed.'
