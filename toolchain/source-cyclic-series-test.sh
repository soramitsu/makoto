#!/bin/sh
# S0 archives for a cyclic sequence of fixed-size words.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cyclic-series.XXXXXXXX")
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
spec fn value(k: int) -> u8 {
    (k * 47 + 11) as% u8
}

spec fn series(k: int) -> [u64; 3]
    requires 0 <= k
    decreases k
{
    if k == 0 { [0u64; 3] }
    else if (k - 1) % 24 == 0 {
        [0u64; 3].update(0, value(k - 1) as u64)
    } else {
        let pos = (k - 1) % 24;
        let data = series(k - 1);
        let next = data[pos / 8] | ((value(k - 1) as u64) <<% (((pos % 8) * 8) as u32));
        data.update(pos / 8, next)
    }
}

pub fn echo(x: u64) -> u64;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/90 archive-coverage-v342 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 877ffd455077f5053ad66a0085eefdd705e19daff955c621d83e286dab8a1f56 \
    79febdb4451f5761cfff849580067ec997f4cc1308c76769e031c5902ebb189b 16
sed 's@model/90 archive-coverage-v342@model/89 archive-coverage-v340@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v89 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::series#d.refinement.1' "$work/report"
grep -q '^total 16 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v89 "$pkg" "$work/old"
refuse 2 source-archive-v90 "$pkg" "$pin"
"$derive" source-model-v90 "$pkg" "$pin" > "$work/report"
grep -q '^total 16 .* cyclic_series 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v90 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v90 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 16
grep -F '"id":"factory::series#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/90","method":1176}'
check=source-model-selections-v90
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1176}/"method":1173}/' 's/"method":1176}/"method":976}/' 's/"method":1176}/"method":1177}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1176.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336 338 340; do
    version=$((version + 1))
    sed "s@model/90 archive-coverage-v342@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/90@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 89

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed 's/% 24;/% 25;/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 9f2d172a927ef26ec0ade066ac5ab748cb6e4d690d4b8ce2b98d65e556418862 \
    059ec20c0aff0f4444c8f640c66109b119970647b0eac594e01daa0329e7533e 16
rc=0
"$derive" source-model-v90 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::series#d.spec_wf.7' "$work/report"
grep -Fxq 'open factory::series#d.spec_wf.13' "$work/report"
grep -Fxq 'open factory::series#d.refinement.1' "$work/report"
grep -q '^total 16 .* cyclic_series 0 .*open 3$' "$work/report"
refuse 3 source-model-candidate-v90 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v90 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a cyclic fixed-size buffer and rejected a byte position beyond its capacity.'
