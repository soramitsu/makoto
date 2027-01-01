#!/bin/sh
# S0 archives for a remaining count after an early return.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-remaining-entry.XXXXXXXX")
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

pub fn add(s: &mut Batch, start: usize, end: usize);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn add(s: &mut Batch, start: usize, end: usize) {
    if start > end || (end - start) as u64 > u64::MAX - s.count { return; }
    let mut at = start;
    if at < end { s.count += 1; at += 1; }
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
    printf 'makoto-source-model/92 archive-coverage-v346 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives e7af424128d06fdcd75d2969b6676590a3bcaa08e7cfdc9a664724df8a0cbdf2 \
    c79fafc3391a01b62fe2608642b6db792357b52adaf8746d3233571ff923d73c 17
sed 's@model/92 archive-coverage-v346@model/91 archive-coverage-v344@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v91 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s20.invariant_entry.3' "$work/report"
grep -q '^total 17 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v91 "$pkg" "$work/old"
refuse 2 source-archive-v92 "$pkg" "$pin"
"$derive" source-model-v92 "$pkg" "$pin" > "$work/report"
grep -q '^total 17 .* remaining_entry 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v92 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v92 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 17
grep -F '"id":"factory::add#s20.invariant_entry.3",' "$wire" | grep -Fq '"profile":"makoto-model-selection/92","method":1178}'
check=source-model-selections-v92
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1178}/"method":1177}/' 's/"method":1178}/"method":978}/' 's/"method":1178}/"method":1179}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1178.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336 338 340 342 344; do
    version=$((version + 1))
    sed "s@model/92 archive-coverage-v346@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/92@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 91

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/u64::MAX - s.count/u64::MAX - 1/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 096465b1e4c295294ebbcf31d209bd25b22f930bb9e227035c0616bf79890e81 \
    9e78ecf0246840d3d709c615bd051ef46fd43d12fe2aa73a1f437463b67d12ed 17
rc=0
"$derive" source-model-v92 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s14.overflow.1' "$work/report"
grep -Fxq 'open factory::add#s19.invariant_entry.3' "$work/report"
grep -q '^total 17 .* remaining_entry 0 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v92 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v92 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified the remaining range through an early return and rejected a guard ignoring the starting count.'
