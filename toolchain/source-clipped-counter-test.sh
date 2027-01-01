#!/bin/sh
# S0 archives for a counter increment bounded by the remaining range.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-clipped-counter.XXXXXXXX")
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

pub fn add(s: &mut Batch, start: usize, end: usize)
    requires start <= end
    requires s.count as int + (end as int - start as int) <= u64::MAX;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn add(s: &mut Batch, start: usize, end: usize) {
    if s.count != 0 { s.words = [1u64; 2]; }
    let count = if end - start < 8 { end - start } else { 8usize };
    s.words = [0u64; 2];
    s.count += count as u64;
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/85 archive-coverage-v332 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 562dd53b75933a4821fccbb33aaaa0e809623bdef89149bdf654c3eeda2dd522 \
    966324adb5d166e20c18531ee5dfbdcf02cb83ff522d3998bce542c8ce8f8f15 4
sed 's@model/85 archive-coverage-v332@model/84 archive-coverage-v330@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v84 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s15.overflow.1' "$work/report"
grep -q '^total 4 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v84 "$pkg" "$work/old"
refuse 2 source-archive-v85 "$pkg" "$pin"
"$derive" source-model-v85 "$pkg" "$pin" > "$work/report"
grep -q '^total 4 .* clipped_counter 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v85 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v85 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 4
grep -F '"id":"factory::add#s15.overflow.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/85","method":1209}'
check=source-model-selections-v85
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1209}/"method":1208}/' 's/"method":1209}/"method":1009}/' 's/"method":1209}/"method":1210}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1209.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330; do
    version=$((version + 1))
    sed "s@model/85 archive-coverage-v332@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/85@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 84

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/else { 8usize/else { 9usize/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 12691537917328a5bf53ca27d9c625563e9ca1740e113672e8678193248d316b \
    8550f990dc437ed0f8dc208efd0c921cabb991e7c47f5159f93ae84eaffc6a67 4
rc=0
"$derive" source-model-v85 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s15.overflow.1' "$work/report"
grep -q '^total 4 .* clipped_counter 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v85 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v85 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified an increment capped by the available range and rejected a larger step on the other branch.'
