#!/bin/sh
# S0 archives for a guarded increment of a scalar record field.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-counter-increment.XXXXXXXX")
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
    pub words: [u64; 2],
    pub count: u64,
}

pub fn add(s: &mut Batch, reset: bool) -> bool
    ensures result ==> s.count == old(s).count + 1;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn add(s: &mut Batch, reset: bool) -> bool {
    if s.count == u64::MAX { return false; }
    if reset { s.words = [0u64; 2]; }
    s.count += 1;
    true
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/83 archive-coverage-v328 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 12a2b564269cbce853845128a9d44edc2a09300f6b2cae51bd9360971b049f04 \
    97b582978cd73099fb6fe9067f7cee5e97e20deecdd5bacb02d8b82a9c0b3042 3
sed 's@model/83 archive-coverage-v328@model/82 archive-coverage-v326@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v82 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s8.overflow.1' "$work/report"
grep -q '^total 3 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v82 "$pkg" "$work/old"
refuse 2 source-archive-v83 "$pkg" "$pin"
"$derive" source-model-v83 "$pkg" "$pin" > "$work/report"
grep -q '^total 3 .* counter_increment 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v83 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v83 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 3
grep -F '"id":"factory::add#s8.overflow.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/83","method":1207}'
check=source-model-selections-v83
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1207}/"method":1206}/' 's/"method":1207}/"method":1007}/' 's/"method":1207}/"method":1208}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1207.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326; do
    version=$((version + 1))
    sed "s@model/83 archive-coverage-v328@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/83@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 82

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/== u64::MAX/== 1/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives c252462524a65e9ee9a96b1fdb1dffc95540bfcae876cc8de557a99fe6d9b3d6 \
    2044299eed7b7c11766e76765e9614ad14ee82ea428ea83b6b6ff6cc2c754a90 3
rc=0
"$derive" source-model-v83 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s8.overflow.1' "$work/report"
grep -q '^total 3 .* counter_increment 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v83 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v83 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a guarded counter increment through both branches and rejected the wrong saturation check.'
