#!/bin/sh
# Independent S0 hashes for an exhaustive Bool join, a size check and
# a negative control with its own source and statement identities.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extents.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/gauge
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "gauge"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["gauge"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/gauge.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Gauge {
    pub failed: bool,
    pub written: usize,
}

pub fn result_size(cursor: Gauge) -> Option<usize>
    ensures result == (if cursor.failed { None } else { Some(cursor.written) });

pub fn write(data: &mut [u8]) -> Option<usize>
    ensures result == (if data.len() < 11 { None } else { Some(11usize) })
    ensures result == None ==> data == old(data);
SOURCE
cat > "$pkg/src/gauge.mkt" <<'SOURCE'
pub fn result_size(cursor: Gauge) -> Option<usize> {
    if cursor.failed { None } else { Some(cursor.written) }
}

pub fn write(data: &mut [u8]) -> Option<usize> {
    if data.len() < 11 { return None; }
    let tag = b"abc";
    let mut i: usize = 0;
    while i < tag.len() decreases tag.len() - i {
        data[i] = tag[i];
        i += 1;
    }
    Some(tag.len() + 8)
}
SOURCE
pin=$work/pin
wire=$work/wire
bind() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/44 archive-coverage-v250 sha256:%s sha256:%s sha256:%s 10\n' \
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
bind ea4518bbfd0007962652295ca149f558d7771c71df616322ec18f55afcc18eb8 \
    5d2b2e00f074b08b668ca8610f283f358049607dfb7563b5daddbb1fc3ca8534

# The previous profile cannot use these procedures.
sed 's@model/44 archive-coverage-v250@model/43 archive-coverage-v248@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v43 "$pkg" "$work/old" > "$work/prior" || rc=$?
test "$rc" = 3
grep -q '^total 10 .* open 3$' "$work/prior"
"$derive" source-model-v44 "$pkg" "$pin" > "$work/report"
grep -q '^total 10 .* branch_bounds 1 conditional_lengths 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v44 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v44 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 10
awk -F '"' '/"method":103[45]}$/ {print "open", $12}' "$wire" > "$work/new"
grep '^open ' "$work/prior" | cmp - "$work/new"
check=source-model-selections-v44
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v43 "$pkg" "$work/old" "$wire"
for edit in 's/"method":1034}/"method":1035}/' 's/"method":1035}/"method":1031}/' \
    's/"method":1035}/"method":01035}/' '1d'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build
done

# The returned length is one byte too short in the modified program.
sed 's/+ 8)/+ 7)/' "$pkg/src/gauge.mkt" > "$work/short"
cp "$work/short" "$pkg/src/gauge.mkt"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
bind d65efad4e816752c61185ac19f042a95c0ea0dcdb99a697902433f52f470693e \
    3818efacf827f89e965d8beeffb4974512778927dc8f22e2e7e12c356cbd4264
rc=0
"$derive" source-model-v44 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open gauge::write#s20.postcondition.1' "$work/report"
grep -q '^total 10 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v44 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v44 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified guarded returns and both build modes. Rejected altered selections and the false length.'
