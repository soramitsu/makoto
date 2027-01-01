#!/bin/sh
# Independently exported S0 statements for unsigned array refinements at four widths.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-words.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/widths
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "widths"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["widths"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/widths.spec.mkt" <<'SOURCE'
const WORDS: [u64; 2] = [2, 7];

spec fn fill(a: [u64; 2], x: u64, flip: bool) -> [u64; 4] {
    [a[0], WORDS[0], WORDS[1] ^ x, if flip { !WORDS[0] } else { WORDS[1] }]
}

pub fn echo(x: u64) -> u64
    ensures result == x;

const BYTES: [u8; 2] = [6, 255];
const SHORTS: [u16; 2] = [300, 65535];
const LONGS: [u32; 2] = [1, 4294967295];

spec fn bytes(a: [u8; 2], x: u8, flag: bool) -> [u8; 4] {
    [a[1], BYTES[1], BYTES[0] & x, if flag { !BYTES[1] } else { BYTES[0] }]
}

spec fn shorts(a: [u16; 2], x: u16, flag: bool) -> [u16; 4] {
    [a[1], SHORTS[0], SHORTS[0] | x, if flag { !SHORTS[1] } else { SHORTS[0] }]
}

spec fn longs(a: [u32; 2], x: u64) -> [u32; 3] {
    [a[0], LONGS[0] ^ (x as% u32), LONGS[1] ^ ((x >> 32) as u32)]
}
SOURCE
cat > "$pkg/src/widths.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 {
    x
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/64 archive-coverage-v290 sha256:%s sha256:%s sha256:%s 25\n' \
        "$1" "$2" "$2" > "$pin"
    for mode in ordinary published; do
        "$derive" export-model-v1 "$pkg" "$pin" "--$mode" > "$work/$mode"
        test "$(shasum -a 256 < "$work/$mode" | cut -c1-64)" = "$2"
    done
    cmp "$work/ordinary" "$work/published"
}
refuse() {
    status=0
    expected=$1
    shift
    "$derive" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = "$expected"
    test ! -s "$work/refused"
}
check_archives e166e7f018a3b10ee96a168dbd0945d4661298ce9306bd5f7b5f66c41340d8a3 \
    7d0b28ab3387df95dd1630711efdc0c3e163fee5b51bbcfb1fbb3f7372de720d
sed 's@model/64 archive-coverage-v290@model/63 archive-coverage-v288@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v63 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for item in fill bytes shorts longs; do
    grep -Fxq "open widths::$item#d.refinement.1" "$work/report"
done
grep -q '^total 25 .* open 4$' "$work/report"
refuse 1 issue-model-selections-v63 "$pkg" "$work/old"
"$derive" source-model-v64 "$pkg" "$pin" > "$work/report"
grep -q '^total 25 .* fixed_words 4 .*open 0$' "$work/report"
"$derive" source-model-candidate-v64 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v64 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 25
for item in fill bytes shorts longs; do
    grep -F '"id":"widths::'"$item"'#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/64","method":1220}'
done
check=source-model-selections-v64
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1220}/"method":1221}/' 's/"method":1220}/"method":1020}/' '6d' '6p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v63 "$pkg" "$work/old" "$wire" --build

# Index 2 cannot use the element refinement of a two-element input.
spec=$pkg/src/widths.spec.mkt
cp "$spec" "$work/original"
sed 's/\[a\[0\], WORDS/[a[2], WORDS/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 3a80e01c8713fbe630aa2f492f57413741c4e945a0ad95c926e930e0bf12c7a9 \
    9ccf04f1a854ede578ae42cd5d5e0401cc200625c73ef2acdde2e26b333103c6
rc=0
"$derive" source-model-v64 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open widths::fill#d.spec_wf.1' "$work/report"
grep -Fxq 'open widths::fill#d.refinement.1' "$work/report"
grep -q '^total 25 .* fixed_words 3 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v64 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v64 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified typed array literals at four widths and rejected an out-of-range read.'
