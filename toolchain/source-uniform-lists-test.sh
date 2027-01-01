#!/bin/sh
# S0 archives for a fixed list returned by a four-argument call.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-uniform-lists.XXXXXXXX")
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
spec fn fold(a: [u64; 2], b: [u64; 2], n: u64, flip: bool) -> [u64; 2] {
    [a[0] ^ b[0], n ^ b[1]]
}

spec fn pair(a: [u64; 2], b: [u64; 2], n: u64, flip: bool) -> [u64; 2] {
    fold(a, b, n, flip)
}

pub fn read(x: u64) -> u64;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn read(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/75 archive-coverage-v312 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 4791b43ecd0209caca812583e0dec1f886a1d98ab9323a9563871704538dff04 \
    e2392f7e6e71b7c2c097093957524ca8585fae38e910af3489213bc7de18e325 5
sed 's@model/75 archive-coverage-v312@model/74 archive-coverage-v310@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v74 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::pair#d.refinement.1' "$work/report"
grep -q '^total 5 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v74 "$pkg" "$work/old"
refuse 2 source-archive-v75 "$pkg" "$pin"
"$derive" source-model-v75 "$pkg" "$pin" > "$work/report"
grep -q '^total 5 .* uniform_lists 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v75 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v75 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 5
grep -F '"id":"factory::pair#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/75","method":1218}'
check=source-model-selections-v75
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1218}/"method":1217}/' 's/"method":1218}/"method":1018}/' 's/"method":1218}/"method":1219}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1218.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310; do
    version=$((version + 1))
    sed "s@model/75 archive-coverage-v312@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/75@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 74

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed -e 's/\[u64; 2\]/[u32; 2]/g' -e 's/n \^ b\[1\]/n as u32/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 37349d3dc8b697756245265f8f2b3a14c004704935c9b3936c31970fa7be2658 \
    522455ac19e8d4ca7cd4b949aa47a4dbb10fe8539eeadf837fcfaad9cba164e9 5
rc=0
"$derive" source-model-v75 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::fold#d.spec_wf.3' "$work/report"
grep -Fxq 'open factory::fold#d.refinement.1' "$work/report"
grep -Fxq 'open factory::pair#d.refinement.1' "$work/report"
grep -q '^total 5 .* uniform_lists 0 .*open 3$' "$work/report"
refuse 3 source-model-candidate-v75 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v75 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a uniform unsigned list and rejected an out-of-range narrowing cast.'
