#!/bin/sh
# S0 archives for a slice after two short-circuit guards.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pending-slice.XXXXXXXX")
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

pub fn add(s: &Batch, data: &[u8], start: usize, end: usize);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
fn consume(data: &[u8], start: usize, count: usize)
    requires start <= data.len() && count <= data.len() - start
{
}

pub fn add(s: &Batch, data: &[u8], start: usize, end: usize) {
    if start > end || end > data.len() || (end - start) as u64 > u64::MAX - s.count {
        return;
    }
    if (s.count == 0 || s.count % 16 != 0) && end - start <= 16 - (s.count % 16) as usize {
        return;
    }
    let at = start;
    let offset = (s.count % 16) as usize;
    if offset != 0 {
        let take = 16 - offset;
        consume(&data, start, take);
    }
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/93 archive-coverage-v348 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 21bfb74962811e69f82f7088919f67f62c716b7c7b2f74ece1a56db3e8e4d4bb \
    e337e7a5477b07a06a979a54e10cafcb2f7d26f086ec36e880b10bddf45a3e78 12
sed 's@model/93 archive-coverage-v348@model/92 archive-coverage-v346@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v92 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s42.precondition.1' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v92 "$pkg" "$work/old"
refuse 2 source-archive-v93 "$pkg" "$pin"
"$derive" source-model-v93 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* pending_slice 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v93 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v93 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
grep -F '"id":"factory::add#s42.precondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/93","method":1179}'
check=source-model-selections-v93
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1179}/"method":1178}/' 's/"method":1179}/"method":979}/' 's/"method":1179}/"method":1180}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1179.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336 338 340 342 344 346; do
    version=$((version + 1))
    sed "s@model/93 archive-coverage-v348@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/93@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 92

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/let take = 16/let take = 32/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 5400a7b3d7fad29c6cfc5fcea92df451f049ff4ff0ffdf3df52eaf282e621211 \
    19ec0604a4c64f766290d8c0be042aa3840825be0b99ddcf43e0955da53c79af 12
rc=0
"$derive" source-model-v93 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s42.precondition.1' "$work/report"
grep -q '^total 12 .* pending_slice 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v93 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v93 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified slice bounds after two short-circuit guards and rejected a doubled width.'
