#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-views-v18.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v18
source=source-model-v18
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
    printf 'makoto-source-model/18 archive-coverage-v198 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/views
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
spec=$pkg/src/view.spec.mkt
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
pub fn clear(output: &mut [u8]) -> bool
    ensures !result ==> output@ == old(output)@;

example clear([1, 2] => [1, 2]) == false;
example clear([1, 2] => [3, 2]) != false;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn clear(output: &mut [u8]) -> bool {
    false
}
SOURCE
cp "$body" "$work/clear"
cp "$spec" "$work/public"
reference 92a8539081184d817e3af21fdf3492bab21068fbeb400610bde03828b0c02e92 \
    cd0227d863f6a1be33a1125911f53b6f591d3944c0da86d4261ef81091a68be9 5
accepted 5
check 1 source-model-candidate-v17 "$pkg" "$lock"
sed 's/\[3, 2\]) != false/[3, 2]) == false/' "$work/public" > "$spec"
check 1 "$source" "$pkg" "$pin"
reference 8effd98c966237b2dfe9ddd08aab12634a6d295f64e754447f64441d0d239608 \
    1511dc80c9aab651c28328a9398259f2ecd72762546e8a30cee1b9baa4c85356 5
incomplete 'view::@example2#d.example.2' 5
for edit in 's/old(output)@/old(output[0])@/' 's/old(output)@/old(missing)@/' \
    's/old(output)@/old(output, output)@/'; do
    sed "$edit" "$work/public" > "$spec"
    refused
done
cp "$work/public" "$spec"
sed '/^    false/i\
    if output.len() > 0 { output[0] = 0; }
' "$work/clear" > "$body"
reference 0ad8b488edc521c67a725e53b419a8c7d6993743789f8fc181134677d4cb2516 \
    79d703851cd41b3b8ba1ca90d2567d6e9f56975548c895b6c39fe51c68588127 6
incomplete 'view::clear#s5.postcondition.1' 6

cp "$work/clear" "$body"
cat >> "$pkg/src/view.spec.mkt" <<'SOURCE'

#[derive(Copy)]
pub struct Pair {
    pub bytes: [u8; 2],
    pub size: u8,
}

spec fn two(entries: Seq<u8>) -> bool {
    entries.len() == 2
}

pub fn tiny(pair: Pair) -> bool
    ensures result == two(pair.bytes@);

example tiny(Pair { bytes: [1, 2], size: 2 }) == true;
example tiny(Pair { bytes: [0, 0], size: 2 }) != false;
SOURCE
cat >> "$pkg/src/view.mkt" <<'SOURCE'

pub fn tiny(pair: Pair) -> bool {
    true
}
SOURCE
reference e50bf49b49d25a25565737ac8169abc00aade7bac5a0bd7bcd326982366ecb69 \
    3685a030a58f192d5613bd11ec5e19fea034179dc83d56921bbcf74e7dc1967f 10
accepted 10
cp "$spec" "$work/field"
for edit in 's/pair.bytes@/pair.size@/' 's/pair.bytes@/pair.missing@/' \
    's/pub bytes: \[u8; 2\]/pub bytes: [u16; 2]/'; do
    sed "$edit" "$work/field" > "$spec"
    refused
done
cp "$work/field" "$spec"
sed 's/    true/    false/' "$body" > "$work/false"
cp "$work/false" "$body"
reference b20691a53fa1be9cb0ed351cade170adfd92584e4c0708b2425254114aef146d \
    145fa0880c6537a122a774a8483917eabe028770b6df9585a4029c473ea63b8d 10
incomplete 'view::tiny#s0.postcondition.1' 10

cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn at(i: usize) -> u8
    requires i < 3
    ensures result <= 255;

example at(0) == 3;
example at(1) == 3;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
const LENGTH: usize = 3;

pub fn at(i: usize) -> u8 {
    let scratch: [u8; LENGTH] = [3u8; LENGTH];
    scratch[i]
}
SOURCE
reference 8b439593b508fcc645659f22df3a1c837560a058b7587eea1075aa100c261c7f \
    5326f31a9e4b6a9e08c7596754d75be12e87d5d17b00ad9a0398f6273c0eefcd 8
accepted 8
check 1 source-model-candidate-v17 "$pkg" "$lock"
cp "$body" "$work/length"
for edit in 's/3u8; LENGTH/3u8; 2/' 's/3u8; LENGTH/3u16; LENGTH/' \
    's/usize = 3/u8 = 3/' 's/usize = 3/usize = 65536/' \
    's/3u8; LENGTH/3u8; UNKNOWN/'; do
    sed "$edit" "$work/length" > "$body"
    refused
done
sed '/^    let scratch/i\
    let LENGTH: usize = 2;
' "$work/length" > "$body"
refused
cp "$work/length" "$body"
sed 's/requires i < 3/requires i <= 3/' "$spec" > "$work/false"
cp "$work/false" "$spec"
reference e302628fd3ce163e60013f7c9fda5ea8559e12b2baa8fd9b8f59314c4eda9316 \
    d83a77802c9fe55c8951c7cdccfc38a8cfc277c563f88b9ed872e39013a852c9 8
incomplete 'view::at#s1.bounds.1' 8
echo 'Entry-state and field views and module-local capacities passed.'
