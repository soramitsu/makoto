#!/bin/sh
# Independently exported S0 statements for safe and unsafe reads through a literal table.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-literal-slots.XXXXXXXX")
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

spec fn select(m: [u32; 3], n: int) -> int
    requires 0 <= n <= 4
{
    let p = ((n - 1) % 3) * 2;
    m[ORDER[p + 1] as int] as int
}

pub fn echo(n: u32) -> u32
    ensures result == n;
SOURCE
cat > "$pkg/src/slots.mkt" <<'SOURCE'
pub fn echo(n: u32) -> u32 {
    n
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/61 archive-coverage-v284 sha256:%s sha256:%s sha256:%s 4\n' \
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
check_archives cd1ba18975fa934e7684e48eb5f39722a35359db19d0d2ddd8ce2019935b959c \
    de55419d666fd984bb5374fd28a6799799e9eb6e157effe6b1ccce331389650f
sed 's@model/61 archive-coverage-v284@model/60 archive-coverage-v282@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v60 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open slots::select#d.spec_wf.3' "$work/report"
grep -q '^total 4 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v60 "$pkg" "$work/old"
"$derive" source-model-v61 "$pkg" "$pin" > "$work/report"
grep -q '^total 4 .* literal_slots 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v61 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v61 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 4
grep -F '"id":"slots::select#d.spec_wf.3",' "$wire" | grep -Fq '"profile":"makoto-model-selection/61","method":1200}'
check=source-model-selections-v61
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1200}/"method":1201}/' 's/"method":1200}/"method":1170}/' '3d' '3p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v60 "$pkg" "$work/old" "$wire" --build
# With n = 3, the last entry selects m[3] in a three-element array.
spec=$pkg/src/slots.spec.mkt
cp "$spec" "$work/original"
sed 's/0, 2\];/0, 3];/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 8e7706e7d9f889cd185f427fcf8e9fe5bbeb92036e9fd555cde009f26881f58c \
    9b46f3e967198e852475a39b2f97877d9ee5cad0f7e8feff35d194c90dccffd8
rc=0
"$derive" source-model-v61 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open slots::select#d.spec_wf.3' "$work/report"
grep -q '^total 4 .* literal_slots 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v61 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v61 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified every literal slot and rejected a reachable out-of-bounds index.'
