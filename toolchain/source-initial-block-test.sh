#!/bin/sh
# S0 archives for a guarded list initializer.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-initial-block.XXXXXXXX")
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
const START: [u64; 2] = [2, 9];

spec fn fold(a: [u64; 2], b: [u64; 2], n: u64, flip: bool) -> [u64; 2] {
    [a[0] ^ b[0], n ^ b[1]]
}

spec fn waves(data: Seq<u8>, n: int) -> [u64; 2]
    requires 0 <= n && 8 * n <= data.len()
    decreases n
{
    if n == 0 {
        START.update(0, START[0] ^ 7)
    } else {
        let prior = waves(data, n - 1);
        fold(prior, START, n as% u64, false)
    }
}

pub fn make(data: &[u8]) -> [u64; 2]
    ensures result == waves(data, 0);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn make(data: &[u8]) -> [u64; 2] {
    let mut out = START;
    out[0] ^= 7;
    out
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/76 archive-coverage-v314 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 12e8696e553b0c65671fdc3442d996f5b417ee48e1c563ad45c4bb4a961b1e70 \
    543b3c179e69cc3ab5372682dd8f42c43504ce122f57272ef7835a139cedb7b3 12
sed 's@model/76 archive-coverage-v314@model/75 archive-coverage-v312@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v75 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s5.postcondition.1' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v75 "$pkg" "$work/old"
refuse 2 source-archive-v76 "$pkg" "$pin"
"$derive" source-model-v76 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* initial_block 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v76 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v76 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
grep -F '"id":"factory::make#s5.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/76","method":1219}'
check=source-model-selections-v76
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1219}/"method":1218}/' 's/"method":1219}/"method":1019}/' 's/"method":1219}/"method":1220}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1219.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312; do
    version=$((version + 1))
    sed "s@model/76 archive-coverage-v314@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/76@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 75

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/7;/8;/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives ee6a68fd2a40080a4933d6c95339249d6bdb24717a90c8780a4d1539517575ac \
    41b2fe41ce196910320a24bd97c8d044a6497c7d5ec4c386624b568b4e579cd6 12
rc=0
"$derive" source-model-v76 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s5.postcondition.1' "$work/report"
grep -q '^total 12 .* initial_block 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v76 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v76 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a guarded array initializer and rejected a changed element update.'
