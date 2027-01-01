#!/bin/sh
# S0 archives for a record preserved on the zero branch.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-zero-record.XXXXXXXX")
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
    pub flag: bool,
}

spec fn after(s: Batch, data: Seq<u8>, start: int, n: int) -> Batch {
    if n == 0 { s }
    else { Batch { flag: false } }
}

pub fn add(s: &mut Batch, data: &[u8], start: usize, n: usize) -> bool
    ensures result ==> s == after(old(s), data, start as int, n as int);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn add(s: &mut Batch, data: &[u8], start: usize, n: usize) -> bool {
    if n == 0 { return true; }
    false
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/87 archive-coverage-v336 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives ed935f01c44471e925f01f3fc11b83afe4e725f2b4e84e7ba3abad5cc9b8445e \
    00e90669ed716a6454882f0788cba53114fb3348193e29a7de3ec9aa6225e16c 2
sed 's@model/87 archive-coverage-v336@model/86 archive-coverage-v334@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v86 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s2.postcondition.1' "$work/report"
grep -q '^total 2 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v86 "$pkg" "$work/old"
refuse 2 source-archive-v87 "$pkg" "$pin"
"$derive" source-model-v87 "$pkg" "$pin" > "$work/report"
grep -q '^total 2 .* zero_record 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v87 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v87 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 2
grep -F '"id":"factory::add#s2.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/87","method":1171}'
check=source-model-selections-v87
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1171}/"method":1199}/' 's/"method":1171}/"method":971}/' 's/"method":1171}/"method":1172}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1171.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334; do
    version=$((version + 1))
    sed "s@model/87 archive-coverage-v336@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/87@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 86

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/if n == 0/if n == 1/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives dd5828e7cacfcb910a7802a63cfefdd57e5eca5f5d4d472c46d627a6df73afb6 \
    427a17eb004021fe1f7b47d9f7808333ee5f82443956d857e4e2d9db724f1e35 2
rc=0
"$derive" source-model-v87 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::add#s2.postcondition.1' "$work/report"
grep -q '^total 2 .* zero_record 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v87 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v87 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified an unchanged record for a zero-size operation and rejected a different guard.'
