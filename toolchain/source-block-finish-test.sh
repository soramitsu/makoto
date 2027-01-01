#!/bin/sh
# S0 archives for a final block after a guarded loop.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-block-finish.XXXXXXXX")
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

spec fn finish(data: Seq<u8>) -> [u64; 2] {
    let n = if data.len() == 0 { 0 } else { (data.len() - 1) / 8 };
    let prior = waves(data, n);
    let next = pack(data, 8 * n, data.len() - 8 * n);
    fold(prior, next, data.len() as% u64, true)
}

pub fn advance(data: &[u8]) -> [u64; 2]
    ensures result == finish(data);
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
    let at = 8 * n;
    let final_part = load(&data, at, data.len() - at);
    apply(state, &final_part, data.len() as% u64, true)
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/78 archive-coverage-v318 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 8113a4b86ef5d82608c846604201ea7fd13acf11977dd50332a52aa14dba6c97 \
    4f6139b2db824466c6ec77da3767c1ba618eeb4a5047295531192f9018bf0b1f 35
sed 's@model/78 archive-coverage-v318@model/77 archive-coverage-v316@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v77 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::advance#s34.postcondition.1' "$work/report"
grep -q '^total 35 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v77 "$pkg" "$work/old"
refuse 2 source-archive-v78 "$pkg" "$pin"
"$derive" source-model-v78 "$pkg" "$pin" > "$work/report"
grep -q '^total 35 .* block_finish 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v78 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v78 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 35
grep -F '"id":"factory::advance#s34.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/78","method":1202}'
check=source-model-selections-v78
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1202}/"method":1201}/' 's/"method":1202}/"method":1002}/' 's/"method":1202}/"method":1203}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1202.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316; do
    version=$((version + 1))
    sed "s@model/78 archive-coverage-v318@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/78@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 77

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/data.len() as% u64, true/at as% u64, true/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 28fa24cbba96d924c14406fc0c511b58733460f791190ffafc2a4e6a4a1629c6 \
    0a68316d6af7872bdbedd3a95324af8dea179f4ed9bd3e7cf20b67e9e8fa1801 35
rc=0
"$derive" source-model-v78 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::advance#s33.postcondition.1' "$work/report"
grep -q '^total 35 .* block_finish 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v78 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v78 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a final block after loop exit and rejected an incorrect input length.'
