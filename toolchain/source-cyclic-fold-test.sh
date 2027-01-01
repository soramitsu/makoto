#!/bin/sh
# S0 archives for a recursive fold over a cyclic sequence.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cyclic-fold.XXXXXXXX")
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

spec fn combine(prev: [u64; 2], input: [u64; 3], at: u64, final: bool) -> [u64; 2] {
    [prev[0] ^ input[0], prev[1] ^ at]
}

spec fn fold(k: int) -> [u64; 2]
    requires 0 <= k
    decreases k
{
    if k == 0 { [4u64, 7] }
    else if k > 1 && (k - 1) % 24 == 0 {
        combine(fold(k - 1), series(k - 1), (k - 1) as% u64, false)
    } else { fold(k - 1) }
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
    printf 'makoto-source-model/91 archive-coverage-v344 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 2ee7182275f7ccc08553e3b24a026617d9a58a01261c9d2cc6a2800d6ba6f23a \
    7d523eb9fbeac3bd100d8c1879e43cf2f6925f965990c3784a47679248f433cf 27
sed 's@model/91 archive-coverage-v344@model/90 archive-coverage-v342@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v90 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::fold#d.refinement.1' "$work/report"
grep -q '^total 27 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v90 "$pkg" "$work/old"
refuse 2 source-archive-v91 "$pkg" "$pin"
"$derive" source-model-v91 "$pkg" "$pin" > "$work/report"
grep -q '^total 27 .* cyclic_series 1 .*cyclic_fold 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v91 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v91 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 27
grep -F '"id":"factory::fold#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/91","method":1177}'
check=source-model-selections-v91
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1177}/"method":1176}/' 's/"method":1177}/"method":977}/' 's/"method":1177}/"method":1178}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1177.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336 338 340 342; do
    version=$((version + 1))
    sed "s@model/91 archive-coverage-v344@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/91@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 90

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed 's/else { fold(k - 1)/else { fold(k - 2)/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 7865aebba5bc24c564edc649bb2fb2ee7ee9ba4b3c93d4957dc0fc921d4e0154 \
    17c91b1db799ebd93df4d26d7a08888f0f04241ccd6d6f9d6897dc53945375ea 27
rc=0
"$derive" source-model-v91 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::fold#d.spec_wf.4' "$work/report"
grep -Fxq 'open factory::fold#d.refinement.1' "$work/report"
grep -q '^total 27 .* cyclic_series 1 .*cyclic_fold 0 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v91 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v91 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified the guarded fold and rejected a recursive call outside its domain.'
