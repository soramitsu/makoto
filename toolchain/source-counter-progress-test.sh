#!/bin/sh
# S0 archives for a paired increment of a scalar field and cursor.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-counter-progress.XXXXXXXX")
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
    let mut at = start;
    while at < end
        invariant start <= at <= end
        invariant s.count as int == old(s).count as int + (at as int - start as int)
        invariant s.count as int + (end as int - at as int) <= u64::MAX
        decreases end - at
    {
        if s.count != 0 { s.words = [1u64; 2]; }
        let count = if end - at < 8 { end - at } else { 8usize };
        s.words = [0u64; 2];
        s.count += count as u64;
        at += count;
    }
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/86 archive-coverage-v334 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 623cce7192f851bc82ef62d430ded29379ed65d98a389e179f15a3491c6bf343 \
    9084aae66c0e1372086152ea6a1a543e7a37ffa7cb263b2e4d1f01557ce6ac5d 12
sed 's@model/86 archive-coverage-v334@model/85 archive-coverage-v332@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v85 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s1.invariant_preserved.3' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v85 "$pkg" "$work/old"
refuse 2 source-archive-v86 "$pkg" "$pin"
"$derive" source-model-v86 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* clipped_counter 1 .*counter_progress 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v86 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v86 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
grep -F '"id":"factory::add#s1.invariant_preserved.3",' "$wire" | grep -Fq '"profile":"makoto-model-selection/86","method":1199}'
check=source-model-selections-v86
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1199}/"method":1209}/' 's/"method":1199}/"method":999}/' 's/"method":1199}/"method":1198}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1199.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332; do
    version=$((version + 1))
    sed "s@model/86 archive-coverage-v334@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/86@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 85

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/+ (at as int - start as int)/+ (at as int - start as int) * 2/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives f5678e3fd27f39499526cc60d6b8d06fc9f66add66389965fbb96082ad4d3231 \
    fcc3105929c924a2de68641d0e2f279579b5b0b8775aff52a0becddda1227501 12
rc=0
"$derive" source-model-v86 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s1.invariant_preserved.2' "$work/report"
grep -q '^total 12 .* clipped_counter 1 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v86 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v86 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified equal counter and cursor increments and rejected a doubled cursor invariant.'
