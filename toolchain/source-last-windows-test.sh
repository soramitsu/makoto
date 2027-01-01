#!/bin/sh
# S0 archives for final blocks computed from a sequence or a bounded prefix.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-last-windows.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/windows
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "windows"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["windows"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/windows.spec.mkt" <<'SOURCE'
spec fn prefix(data: Seq<u8>, groups: int) -> int
    requires 0 <= groups && 12 * groups <= data.len()
{
    groups
}

spec fn accept(data: Seq<u8>, offset: int, size: int) -> int
    requires 0 <= offset && 0 <= size <= 12 && offset + size <= data.len()
{
    size
}

spec fn whole(data: Seq<u8>) -> int {
    let groups = if data.len() == 0 { 0 } else { (data.len() - 1) / 12 };
    let offset = 12 * groups;
    prefix(data, groups) + accept(data, offset, data.len() - offset)
}

spec fn filler(x: int) -> [u8; 2] { [0u8; 2] }

spec fn limited(data: Seq<u8>, used: int, width: int) -> int
    requires 0 < width <= 8 && 0 <= used <= data.len()
{
    let groups = if used == 0 { 0 } else { (used - 1) / 12 };
    let offset = 12 * groups;
    let unused = filler(groups);
    accept(data, offset, used - offset)
}

pub fn echo(x: u64) -> u64
    ensures result == x;
SOURCE
cat > "$pkg/src/windows.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 {
    x
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/68 archive-coverage-v298 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives d798c1a09aeaebe17b3fa62294dab028fec667b1b4a58de01e1d5ce134f1ac08 \
    427fa0dc38bc5bc5bd8b3a90b2cf59d8350f72bf141cad26cc4b841df3d5bc71 7
sed 's@model/68 archive-coverage-v298@model/67 archive-coverage-v296@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v67 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for id in whole#d.spec_wf.2 whole#d.spec_wf.3 limited#d.spec_wf.2; do
    grep -Fxq "open windows::$id" "$work/report"
done
grep -q '^total 7 .* open 3$' "$work/report"
refuse 1 issue-model-selections-v67 "$pkg" "$work/old"
"$derive" source-model-v68 "$pkg" "$pin" > "$work/report"
grep -q '^total 7 .* last_windows 3 .*open 0$' "$work/report"
"$derive" source-model-candidate-v68 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v68 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 7
for id in whole#d.spec_wf.2 whole#d.spec_wf.3 limited#d.spec_wf.2; do
    grep -F '"id":"windows::'"$id"'",' "$wire" | grep -Fq '"profile":"makoto-model-selection/68","method":1211}'
done
check=source-model-selections-v68
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1211}/"method":1210}/' 's/"method":1211}/"method":1011}/' 's/"method":1211}/"method":1212}/' '2d' '2p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# Retag both the model pin and receipt. No earlier model may replay
# method 1211, including those that already know method 1210.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296; do
    version=$((version + 1))
    sed "s@model/68 archive-coverage-v298@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/68@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 67

# With used = 11 the changed quotient gives start 12 and a negative count.
spec=$pkg/src/windows.spec.mkt
cp "$spec" "$work/original"
sed 's/(used - 1)/(used + 1)/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives e2586c2afd1444a350f7cb2879d5093e6f8f36b25ff5cdab5e5106ce6c239a4e \
    bbb4a9dbbeb8125bf5daf48ff368281f3c8ca4d111e86f214d4fb76c22aa42bf 7
rc=0
"$derive" source-model-v68 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open windows::limited#d.spec_wf.2' "$work/report"
grep -q '^total 7 .* last_windows 2 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v68 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v68 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified final block bounds and rejected an offset beyond a bounded prefix.'
