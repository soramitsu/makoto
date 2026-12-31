#!/bin/sh
# The trusted input is a pin over both the resolved 0.1 package and its
# ordered statements. The verifier receives no statement or witness file.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

expect() {
    expected=$1
    shift
    code=0
    "$derive" source-archive-v1 "$@" >"$tmp/result" 2>"$tmp/errors" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/errors" "$tmp/result" >&2
        echo "source-archive-v1 returned $code, expected $expected for $*" >&2
        exit 1
    fi
    if [ "$code" = 1 ] || [ "$code" = 2 ]; then test ! -s "$tmp/result"; fi
    # Every small control must also pass through both proof-gated
    # translations. A failed proof can report its ID only on stderr.
    if [ "$1" = "$sample" ] && [ "$#" -ge 2 ]; then
        for action in --build --build-checked; do
            status=0
            "$derive" source-archive-v1 "$@" "$action" >"$tmp/unit.c" 2>"$tmp/diagnostic" || status=$?
            if [ "$status" != "$expected" ]; then
                cat "$tmp/diagnostic" >&2
                echo "$action returned $status, expected $expected" >&2
                exit 1
            fi
            if [ "$status" = 0 ]; then
                "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/unit.c" -o "$tmp/unit"
                "$tmp/unit"
            else
                test ! -s "$tmp/unit.c"
                if [ "$status" = 3 ]; then
                    grep -Fxq 'open numbers::identity#s0.postcondition.1' "$tmp/diagnostic"
                fi
            fi
        done
    fi
}

# The two identity implementations are separately pinned, so the false
# one reaches the proof checker and must report its open obligation.
sample=$tmp/sample
mkdir -p "$sample/src"
cat >"$sample/Kamotsu.toml" <<'MANIFEST'
[package]
name = "small"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["numbers"]
MANIFEST
echo 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
echo 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
header='makoto-source-archive/1 archive-coverage-v151'
source=ffeb31cd446720c09ea6c9703a2d9068337ca0998b8a0ad899920fddc49b64e9
archive=f5d13770d64420666641c3365e1fbf7ce82dfdaf78074e2062bb384d7272f2d7
bad_source=b4159d31f25fc908f5a76eeb9b68808706b0aaf7ee27a127bcd48023c65f1f74
bad_archive=1e00e7adc6857d83d554ad047358dd4e3523a82f78ace67aff3d1236b9268da1
echo "$header sha256:$source sha256:$archive 1" >"$tmp/pin"
expect 0 "$sample" "$tmp/pin"
grep -q '^total 1 established 1 .* open 0$' "$tmp/result"
expect 2 "$sample"
expect 2 "$sample" "$tmp/pin" extra
expect 2 "$sample" "$tmp/pin" --build --build
expect 2 "$sample" "$tmp/pin" --build-checked --build
expect 1 "$sample" "$tmp/absent"
expect 1 "$tmp/absent" "$tmp/pin"
for edit in 's@/1 @/01 @' 's/v151/v150/' 's/v151/v0151/' 's/sha256:/SHA256:/' \
    's/ffeb/Ffeb/' 's/f5d1/F5d1/' 's/ffeb/ffea/' 's/f5d1/f5d0/' 's/ 1$/ 2/' \
    's/ 1$/ 0/' 's/ 1$/ 01/' 's/ 1$/ 18446744073709551616/' 's/ 1$/ 1 /' 's/ 1$//'; do
    sed "$edit" "$tmp/pin" >"$tmp/changed"
    expect 1 "$sample" "$tmp/changed"
done
tr -d '\n' <"$tmp/pin" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
cat "$tmp/pin" "$tmp/pin" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
echo 'pub fn identity(x: usize) -> usize { 0 }' >"$sample/src/numbers.mkt"
expect 1 "$sample" "$tmp/pin"
echo "$header sha256:$bad_source sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
echo "$header sha256:$bad_source sha256:$bad_archive 1" >"$tmp/changed"
expect 3 "$sample" "$tmp/changed"
grep -qx 'open numbers::identity#s0.postcondition.1' "$tmp/result"
grep -q '^total 1 established 0 .* open 1$' "$tmp/result"

# Each source has independently pinned bytes and produced the same
# single postcondition under the legacy scanner. Refuse unused invalid
# declarations before asking the proof checker to establish that claim.
printf '%s\n' 'stray' 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
printf '%s\n' 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
echo "$header sha256:b35c87a4c9bbae928ec92020928747844d69ddb211dbacf6051a07b96cababfb sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
printf '%s\n' 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
printf '%s\n' 'pub fn identity(x: usize) -> usize ensures result == x;' 'stray' >"$sample/src/numbers.spec.mkt"
echo "$header sha256:d1630d1e9e359b7f243c2fa837bdd6c87c623800174592138d38ac9a0e48aecb sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
printf '%s\n' 'const GARBAGE: usize = missing();' 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
printf '%s\n' 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
echo "$header sha256:a9cb812491243f6fb6c19c608ffeb943c2a5eaf504c9c026d60fff342695bbd4 sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
printf '%s\n' 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
printf '%s\n' 'const GARBAGE: usize = missing();' 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
echo "$header sha256:76a4390e3f48ef83ae5dbeae9304fd075d9783be4a3cf85413e32d2097b20cb8 sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
printf '%s\n' 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
printf '%s\n' 'use missing::Thing;' 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
echo "$header sha256:dfc6a8fc0b39ba47be5049ed69e50f6ca68b98857b041d660a45e625362c7709 sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"
echo 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"

# The exact source hash matches this unsupported call. No statement
# inventory from the previous package may be reused.
echo 'pub fn identity(x: usize) -> usize { missing(x) }' >"$sample/src/numbers.mkt"
unsupported=8f3e401800f09939419cddf7c45543d06ec4a1331e76a657b4d5f890284642a2
echo "$header sha256:$unsupported sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"

# A correctly pinned empty inventory cannot stand in for a single goal.
echo 'pub fn identity(x: usize) -> usize { x }' >"$sample/src/numbers.mkt"
echo 'pub fn identity(x: usize) -> usize;' >"$sample/src/numbers.spec.mkt"
empty=5ba337546c2c54dd7e09618f7275b57db3984fcfcaf61de762694c49224ea456
definitions=0de9a0b1c30dcb642cb1e822706982a45bc543818cdb50a3de17c058f88f1fa8
echo "$header sha256:$empty sha256:$definitions 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"

# Source mode 1 cannot admit 0.2 under the 0.1 translation assumptions.
echo 'pub fn identity(x: usize) -> usize ensures result == x;' >"$sample/src/numbers.spec.mkt"
sed 's/makoto = "0.1.0"/makoto = "0.2.0"/' "$sample/Kamotsu.toml" >"$tmp/manifest"
mv "$tmp/manifest" "$sample/Kamotsu.toml"
modern=8d5e4e93a365690687f178d2036472e9cf374af9c1dd22de6fdc696e497d2837
echo "$header sha256:$modern sha256:$archive 1" >"$tmp/changed"
expect 1 "$sample" "$tmp/changed"

pin=$here/norito-pinned/source.archive
cp -R "$here/norito-pinned" "$tmp/tree"
echo '// changed dependency' >>"$tmp/tree/simdutf8/src/simdutf8.mkt"
expect 1 "$tmp/tree/norito" "$pin"
expect 0 "$here/norito-pinned/norito" "$pin"
grep -q '^total 2804 .* layoutcheck 9 open 0$' "$tmp/result"
echo 'Regenerated and established 2,804 pinned Norito statements from source. The false identity remained open.'
