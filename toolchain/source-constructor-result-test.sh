#!/bin/sh
# S0 archives for a nested projection of a constructed record.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-constructor-result.XXXXXXXX")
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
    pub second: [u8; 2],
    pub count: u64,
}

#[derive(Copy)]
pub struct Frame {
    pub batch: Batch,
}
pub fn frame(a: [u8; 2], b: [u8; 2]) -> Frame
    ensures result.batch.count == 3;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn frame(a: [u8; 2], b: [u8; 2]) -> Frame {
    let data = Batch { first: a, second: b, count: 3 };
    Frame { batch: data }
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/72 archive-coverage-v306 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 00e55921a77d086c25123298ece686e425635fb479d3b557acb5c10371505e32 \
    bb3a5931a7ccec110daf06b43d33c250db07674d4b25e0115b4240aa75e21d1c 1
sed 's@model/72 archive-coverage-v306@model/71 archive-coverage-v304@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v71 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::frame#s2.postcondition.1' "$work/report"
grep -q '^total 1 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v71 "$pkg" "$work/old"
refuse 2 source-archive-v72 "$pkg" "$pin"
"$derive" source-model-v72 "$pkg" "$pin" > "$work/report"
grep -q '^total 1 .* constructor_result 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v72 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v72 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 1
grep -F '"id":"factory::frame#s2.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/72","method":1215}'
check=source-model-selections-v72
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1215}/"method":1214}/' 's/"method":1215}/"method":1015}/' 's/"method":1215}/"method":1216}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1215.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304; do
    version=$((version + 1))
    sed "s@model/72 archive-coverage-v306@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/72@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 71

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/count: 3/count: 4/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 1e4ae9f1a5ae251cb80dd36794847efa79ea0a073e6396197935b1ae4fd2731a \
    a2168cf460faa5ffc7c802d7180d15f3ab9823ba80cfdcdc55f6cd590576e875 1
rc=0
"$derive" source-model-v72 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::frame#s2.postcondition.1' "$work/report"
grep -q '^total 1 .* constructor_result 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v72 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v72 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a nested scalar projection and rejected a changed constructor value.'
