#!/bin/sh
# S0 archives for a record with updated and repeated arrays.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-written-record.XXXXXXXX")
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
#[derive(Copy)]
pub struct Batch {
    pub first: [u8; 2],
    pub second: [u16; 3],
    pub count: u8,
}

spec fn build(a: [u8; 2], b: [u16; 2]) -> Batch {
    Batch { first: a.update(1, a[1] ^ a[0]), second: [7u16; 3], count: 3 }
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
    printf 'makoto-source-model/73 archive-coverage-v308 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 48d7f069a6a4ead78e7bbd3068aae542c3456e300b7a35696e4be149c53143be \
    c17f7e40fb56d191418d0e1957d9f046c09a584912f33d6990dafb92e4fb796f 4
sed 's@model/73 archive-coverage-v308@model/72 archive-coverage-v306@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v72 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::build#d.refinement.1' "$work/report"
grep -q '^total 4 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v72 "$pkg" "$work/old"
refuse 2 source-archive-v73 "$pkg" "$pin"
"$derive" source-model-v73 "$pkg" "$pin" > "$work/report"
grep -q '^total 4 .* written_record 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v73 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v73 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 4
grep -F '"id":"factory::build#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/73","method":1216}'
check=source-model-selections-v73
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1216}/"method":1215}/' 's/"method":1216}/"method":1016}/' 's/"method":1216}/"method":1217}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1216.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306; do
    version=$((version + 1))
    sed "s@model/73 archive-coverage-v308@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/73@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 72

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed 's/count: 3/count: b[1] as u8/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 6da78d060851a94c0203b6f9c577cf2278343789869ebd7fa4975d846d28bc28 \
    7ca2f7341a8281a56ce44d4c6d3570fca853d811bd48f692950c3276bd2b2011 6
rc=0
"$derive" source-model-v73 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::build#d.refinement.1' "$work/report"
grep -q '^total 6 .* written_record 0 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v73 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v73 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified updated array fields and rejected an unbounded narrowing cast.'
