#!/bin/sh
# Independently exported S0 statements for runtime indices traced through scalar aliases.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed-slots.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/slots
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "slots"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["slots"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/slots.spec.mkt" <<'SOURCE'
const ORDER: [u8; 6] = [2, 1, 0, 1, 0, 2];

pub fn read(data: &[u8; 3], i: usize) -> u8
    requires i < 6;
SOURCE
cat > "$pkg/src/slots.mkt" <<'SOURCE'
pub fn read(data: &[u8; 3], i: usize) -> u8 {
    let order = ORDER;
    let entry = order[i];
    data[entry as usize]
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/63 archive-coverage-v288 sha256:%s sha256:%s sha256:%s 3\n' \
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
check_archives eacdaf6299b52de897a192631326925bdceff8cb51caaa6f2bedd32f653ecfbc \
    c68e08dc3dbbf45bb438a7b3ba168dff0d4b251425f832539303d89d784a09e0
sed 's@model/63 archive-coverage-v288@model/62 archive-coverage-v286@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v62 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open slots::read#s4.bounds.1' "$work/report"
grep -q '^total 3 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v62 "$pkg" "$work/old"
"$derive" source-model-v63 "$pkg" "$pin" > "$work/report"
grep -q '^total 3 .* indexed_slots 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v63 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v63 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 3
grep -F '"id":"slots::read#s4.bounds.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/63","method":1210}'
check=source-model-selections-v63
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1210}/"method":1211}/' 's/"method":1210}/"method":1200}/' '3d' '3p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v62 "$pkg" "$work/old" "$wire" --build
# With i = 5, the last entry selects data[3] in a three-element array.
spec=$pkg/src/slots.spec.mkt
cp "$spec" "$work/original"
sed 's/0, 2\];/0, 3];/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 6916b09a168f34c976133915a63a37575ecc526e7ac8f9f8704f46a68204cd70 \
    a5d927f429a4fba6f9d67c23746e7f6d516be7564bfa102f3f79f219186918c1
rc=0
"$derive" source-model-v63 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open slots::read#s4.bounds.1' "$work/report"
grep -q '^total 3 .* indexed_slots 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v63 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v63 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified array indices through scalar aliases and rejected a reachable out-of-bounds index.'
