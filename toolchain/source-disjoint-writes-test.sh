#!/bin/sh
# S0 archives for a complete ordered writes to a fixed array.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-disjoint-writes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/factory
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "factory"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["factory"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/factory.spec.mkt" <<'SOURCE'
spec fn joined(data: [u64; 2], other: [u64; 2], tag: u64, last: bool) -> [u64; 2] {
    [data[0] ^ other[0], data[1] ^ tag]
}

pub fn echo(x: u64) -> u64;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
fn combine(data: &mut [u64; 2], other: &[u64; 2], tag: u64, last: bool)
    ensures data == joined(old(data), other, tag, last)
{
    data[0] ^= other[0];
    data[1] ^= tag;
}

pub fn echo(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/82 archive-coverage-v326 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 1954f191d1d156da96438f9a43e02caf863c873790e612ed58c042a21dc72caf \
    0fae6f4dfb92298512ac6e6d4d6e3d6474812f07bc7b0a1d68d6b44bc91e3023 8
sed 's@model/82 archive-coverage-v326@model/81 archive-coverage-v324@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v81 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::combine#s10.postcondition.1' "$work/report"
grep -q '^total 8 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v81 "$pkg" "$work/old"
refuse 2 source-archive-v82 "$pkg" "$pin"
"$derive" source-model-v82 "$pkg" "$pin" > "$work/report"
grep -q '^total 8 .* disjoint_writes 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v82 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v82 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 8
grep -F '"id":"factory::combine#s10.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/82","method":1206}'
check=source-model-selections-v82
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1206}/"method":1205}/' 's/"method":1206}/"method":1006}/' 's/"method":1206}/"method":1207}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1206.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324; do
    version=$((version + 1))
    sed "s@model/82 archive-coverage-v326@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/82@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 81

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/data\[1\] \^= tag/data[1] = data[0] ^ tag/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives d1c81fa63077269a0e483054d393021e11511c909debea45993c865d79674c5f \
    44205b3ee0ae55fb06af2157a47c9b33cc00ec96093cbfe6a6a4bf5532e769d4 9
rc=0
"$derive" source-model-v82 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::combine#s11.postcondition.1' "$work/report"
grep -q '^total 9 .* disjoint_writes 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v82 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v82 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified ordered array updates and rejected a read from an already modified element.'
