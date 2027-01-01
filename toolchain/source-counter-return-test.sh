#!/bin/sh
# S0 archives for a returned count after guarded writes.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-counter-return.XXXXXXXX")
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
fn clear(data: &mut [u64; 2]) {
    data[0] = 0;
}

pub fn add(s: &mut Batch, reset: bool) -> bool {
    if s.count == u64::MAX { return false; }
    s.words[0] ^= 3;
    if reset { clear(&mut s.words); }
    s.count += 1;
    true
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/84 archive-coverage-v330 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives e9555cda631e27302ef7d5c7e0e34f1c756734c4fdb38aeed66ff7e4de4a92ca \
    5d545f22dab0d67c18163b343de0afef607657790da2b511055522b490f0234d 5
sed 's@model/84 archive-coverage-v330@model/83 archive-coverage-v328@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v83 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s13.postcondition.1' "$work/report"
grep -q '^total 5 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v83 "$pkg" "$work/old"
refuse 2 source-archive-v84 "$pkg" "$pin"
"$derive" source-model-v84 "$pkg" "$pin" > "$work/report"
grep -q '^total 5 .* counter_increment 1 .*counter_return 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v84 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v84 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 5
grep -F '"id":"factory::add#s13.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/84","method":1208}'
check=source-model-selections-v84
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1208}/"method":1207}/' 's/"method":1208}/"method":1008}/' 's/"method":1208}/"method":1209}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1208.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328; do
    version=$((version + 1))
    sed "s@model/84 archive-coverage-v330@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/84@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 83

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed 's/count + 1;/count + 2;/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 4b2a5bda510394db60fb4a79d004b5bb0e73fb24408d63faaddf8cee6183245b \
    72e4f2a6cd37572e0ec9ff2e5487937c940c5f66491e7633cacfd6b3f898da93 5
rc=0
"$derive" source-model-v84 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s13.postcondition.1' "$work/report"
grep -q '^total 5 .* counter_increment 1 .*counter_return 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v84 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v84 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a returned count after guarded array writes and rejected a claim of two increments.'
