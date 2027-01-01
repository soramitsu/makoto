#!/bin/sh
# S0 archives for a record equal to a pure constructor.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-materialized-record.XXXXXXXX")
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
    pub first: [u8; 2],
    pub second: [u16; 3],
    pub count: u8,
}

spec fn build(a: [u8; 2], b: [u8; 2]) -> Batch {
    let data = a.update(0, a[0] ^ b[1]).update(1, a[1] ^ b[0]);
    Batch { first: data, second: [7u16; 3], count: 3 }
}

pub fn make(a: [u8; 2], b: [u8; 2]) -> Batch
    ensures result == build(a, b);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn make(a: [u8; 2], b: [u8; 2]) -> Batch {
    let mut data = a;
    data[0] ^= b[1];
    data[1] ^= b[0];
    Batch { first: data, second: [7u16; 3], count: 3 }
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/74 archive-coverage-v310 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 9b6c360fdb6bdfbf11fd52bc4790e265862b83d952cc13164553148d1a2f164b \
    e36d46785e42486b26fde5675268ef9f905e6f9942f631614ee90224b409b16a 12
sed 's@model/74 archive-coverage-v310@model/73 archive-coverage-v308@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v73 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s15.postcondition.1' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v73 "$pkg" "$work/old"
refuse 2 source-archive-v74 "$pkg" "$pin"
"$derive" source-model-v74 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* materialized_record 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v74 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v74 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
grep -F '"id":"factory::make#s15.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/74","method":1217}'
check=source-model-selections-v74
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1217}/"method":1216}/' 's/"method":1217}/"method":1017}/' 's/"method":1217}/"method":1218}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1217.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308; do
    version=$((version + 1))
    sed "s@model/74 archive-coverage-v310@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/74@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 73

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/data\[1\] \^= b\[0\]/data[1] ^= b[1]/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 5f21fa1df5825ce643bf24fa1b1c83618b2712de1af77955b8201579a7e31e0e \
    2197535c67e9e30653c42e049c7a6b973bf56e209bf740dfd67a30488361013c 12
rc=0
"$derive" source-model-v74 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s15.postcondition.1' "$work/report"
grep -q '^total 12 .* materialized_record 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v74 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v74 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked

# Updating position zero twice requires reading the updated value.
# The pure expression still reads the original, which makes this false.
sed 's/data\[1\] \^= b\[0\]/data[0] ^= b[0]/' "$work/original" > "$body"
spec=$pkg/src/factory.spec.mkt
cp "$spec" "$work/spec"
sed 's/\.update(1, a\[1\]/.update(0, a[0]/' "$work/spec" > "$spec"
check_archives 73df8a9a5fe476d564b52e80653eddedf37695f882c288239594c25ad2ebe01f \
    d223c89180fccbb1e5d4a8c039ac079040b54acf80de1223db21a61581d31e3e 12
rc=0
"$derive" source-model-v74 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s15.postcondition.1' "$work/report"
grep -q '^total 12 .* materialized_record 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v74 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v74 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
echo 'Verified a pure record construction and rejected an incorrect input index and a repeated write.'
