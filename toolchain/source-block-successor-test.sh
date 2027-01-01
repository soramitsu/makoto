#!/bin/sh
# S0 archives for a guarded block loop.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-block-successor.XXXXXXXX")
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

spec fn pack(data: Seq<u8>, first: int, size: int) -> [u64; 2] {
    START
}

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
        let next = pack(data, 8 * (n - 1), 8);
        fold(prior, next, (8 * n) as% u64, false)
    }
}

pub fn advance(data: &[u8]) -> [u64; 2];
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
fn load(data: &[u8], first: usize, size: usize) -> [u64; 2]
    ensures result == pack(data, first as int, size as int)
{
    START
}

fn apply(a: [u64; 2], b: &[u64; 2], n: u64, flip: bool) -> [u64; 2]
    ensures result == fold(a, b, n, flip)
{
    [a[0] ^ b[0], n ^ b[1]]
}

pub fn advance(data: &[u8]) -> [u64; 2] {
    let mut state = START;
    state[0] ^= 7;
    let n = if data.len() == 0 { 0usize } else { (data.len() - 1) / 8 };
    let mut i: usize = 0;
    while i < n
        invariant i <= n
        invariant state == waves(data, i as int)
        decreases n - i
    {
        let m = load(&data, 8 * i, 8);
        i += 1;
        state = apply(state, &m, (8 * i) as% u64, false);
    }
    state
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/77 archive-coverage-v316 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 3135ad18c1e840c1e96ddd04635756b967eaddd525040f9d55cddd2791f0a439 \
    a59f225bedb72fe1b812ebcaaf90a8130fa887713ba7fb086f200f3e49f858c6 29
sed 's@model/77 archive-coverage-v316@model/76 archive-coverage-v314@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v76 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::advance#s14.invariant_preserved.2' "$work/report"
grep -q '^total 29 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v76 "$pkg" "$work/old"
refuse 2 source-archive-v77 "$pkg" "$pin"
"$derive" source-model-v77 "$pkg" "$pin" > "$work/report"
grep -q '^total 29 .* block_successor 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v77 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v77 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 29
grep -F '"id":"factory::advance#s14.invariant_preserved.2",' "$wire" | grep -Fq '"profile":"makoto-model-selection/77","method":1201}'
check=source-model-selections-v77
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1201}/"method":1219}/' 's/"method":1201}/"method":1001}/' 's/"method":1201}/"method":1202}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1201.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314; do
    version=$((version + 1))
    sed "s@model/77 archive-coverage-v316@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/77@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 76

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/(8 \* i) as%/(4 * i) as%/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives dd60f0f395dd51c056e75476ddd6201361a25502dd1e401aefdc39bf88944d9e \
    007875e16bc2d8a19eb6e1e649c767bc2d2bbcc3957f841e82a23eb31f663786 29
rc=0
"$derive" source-model-v77 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::advance#s14.invariant_preserved.2' "$work/report"
grep -q '^total 29 .* block_successor 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v77 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v77 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a guarded block loop and rejected an incorrect successor stride.'
