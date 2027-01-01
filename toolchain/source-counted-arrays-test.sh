#!/bin/sh
# S0 archives for three guarded recursive array forms and an out-of-bounds edit.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-counted-arrays.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/ordered
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "ordered"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["ordered"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/ordered.spec.mkt" <<'SOURCE'
spec fn first(k: int) -> [u8; 9]
    requires 0 <= k <= 9
    decreases k
{
    if k == 0 { [0u8; 9] }
    else { first(k - 1).update(k - 1, (k - 1) as% u8) }
}

spec fn bytes(input: [u32; 2], k: int) -> [u8; 8]
    requires 0 <= k <= 8
    decreases k
{
    if k == 0 {
        [0u8; 8]
    } else {
        let slot = k - 1;
        let next = (input[slot / 4] >> (((slot % 4) * 8) as u32)) as% u8;
        bytes(input, k - 1).update(slot, next)
    }
}

spec fn words(input: Seq<u8>, start: int, k: int) -> [u64; 2]
    requires 0 <= start && 0 <= k <= 16 && start + k <= input.len()
    decreases k
{
    if k == 0 {
        [0u64; 2]
    } else {
        let data = words(input, start, k - 1);
        let slot = k - 1;
        data.update(slot / 8, data[slot / 8] | ((input[start + slot] as u64) <<% (((slot % 8) * 8) as u32)))
    }
}

pub fn echo(x: u64) -> u64
    ensures result == x;
SOURCE
cat > "$pkg/src/ordered.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 {
    x
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/66 archive-coverage-v294 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 65962fc62a77914f5774a0f0200a094bfe34ea255584af74cff1e4d04d87e0e0 \
    ab387c13218f58dc4994811bc4953ec1dfbc85e8c21093ff6a79d64839263232 26
sed 's@model/66 archive-coverage-v294@model/65 archive-coverage-v292@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v65 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for item in first bytes words; do
    grep -Fxq "open ordered::$item#d.refinement.1" "$work/report"
done
grep -q '^total 26 .* open 3$' "$work/report"
refuse 1 issue-model-selections-v65 "$pkg" "$work/old"
"$derive" source-model-v66 "$pkg" "$pin" > "$work/report"
grep -q '^total 26 .* counted_arrays 3 .*open 0$' "$work/report"
"$derive" source-model-candidate-v66 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v66 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 26
for item in first bytes words; do
    grep -F '"id":"ordered::'"$item"'#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/66","method":1222}'
done
check=source-model-selections-v66
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1222}/"method":1221}/' 's/"method":1222}/"method":1022}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v65 "$pkg" "$work/old" "$wire" --build

# At k = 9 this update would write past the last valid slot.
spec=$pkg/src/ordered.spec.mkt
cp "$spec" "$work/original"
sed 's/first(k - 1).update(k - 1,/first(k - 1).update(k,/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 834fc4cec963fd6f31ffa2f17b8d1fa47731c1e410234e8c1938a7cfdbf21708 \
    5d0106fdee739ad0e592fe3fe4b42d5a4b5a73ce089e58686adb51032fe58162 26
rc=0
"$derive" source-model-v66 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open ordered::first#d.spec_wf.2' "$work/report"
grep -Fxq 'open ordered::first#d.refinement.1' "$work/report"
grep -q '^total 26 .* counted_arrays 2 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v66 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v66 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified guarded recursive array updates and rejected an out-of-range write.'
