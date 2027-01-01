#!/bin/sh
# S0 archives for mixed-width record refinements, with and without a checked cast.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-records.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/records
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "records"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["records"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/records.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Packet {
    pub head: [u64; 2],
    pub words: [u32; 3],
    pub count: u64,
}

const HEAD: [u64; 2] = [3, 7];

spec fn state(head: [u64; 2], words: [u32; 3], n: int) -> Packet {
    Packet { head: head, words: words, count: n as% u64 }
}

spec fn holding(words: [u32; 3], count: u64) -> Packet {
    Packet { head: HEAD, words: words, count: count }
}

pub fn echo(x: u64) -> u64
    ensures result == x;
SOURCE
cat > "$pkg/src/records.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 {
    x
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/65 archive-coverage-v292 sha256:%s sha256:%s sha256:%s %s\n' \
        "$1" "$2" "$2" "$3" > "$pin"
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
check_archives 12dbb83f4ff66b40a85a11e0d946fac2cf855640bad638cf6fb216428dbee18d \
    531e871c9d50951835c4a8daae6abeadb9f70cceb98762a5c71b417695ef826f 3
sed 's@model/65 archive-coverage-v292@model/64 archive-coverage-v290@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v64 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for item in state holding; do
    grep -Fxq "open records::$item#d.refinement.1" "$work/report"
done
grep -q '^total 3 .* open 2$' "$work/report"
refuse 1 issue-model-selections-v64 "$pkg" "$work/old"
"$derive" source-model-v65 "$pkg" "$pin" > "$work/report"
grep -q '^total 3 .* fixed_records 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v65 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v65 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 3
for item in state holding; do
    grep -F '"id":"records::'"$item"'#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/65","method":1221}'
done
check=source-model-selections-v65
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1221}/"method":1220}/' 's/"method":1221}/"method":1021}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v64 "$pkg" "$work/old" "$wire" --build

# A checked cast on an unbounded Int cannot supply the u64 refinement.
spec=$pkg/src/records.spec.mkt
cp "$spec" "$work/original"
sed 's/n as% u64/n as u64/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives aa7d3309dec05b46fee454dc59701568fa3833ec1f1b6d43d2c1666f8e09a17b \
    8d1bcafd7f7574ec9fa9d9ba8c6f9689bfdf6f2ae1a849b637605126c68ae1d6 4
rc=0
"$derive" source-model-v65 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open records::state#d.spec_wf.1' "$work/report"
grep -Fxq 'open records::state#d.refinement.1' "$work/report"
grep -q '^total 4 .* fixed_records 1 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v65 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v65 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified mixed-width record refinements and rejected an unbounded checked cast.'
