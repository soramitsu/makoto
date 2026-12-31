#!/bin/sh
# Check that candidate selection respects the package's own tests and
# examples, even when every input satisfies the learned item's contract.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
LEARN_PARTS=$tmp/parts
export LEARN_PARTS
mkdir "$LEARN_PARTS"
for part in link exam-input general-rows general-learn-input general-digests; do
    sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_PARTS/$part" "$part" &
    jobs="$jobs $!"
done

mkdir -p "$tmp/original/src"
cp "$here/cases/Kamotsu.toml" "$tmp/original/"
cat > "$tmp/original/src/shades.mkt" <<'MKT'
pub fn preview(x: u8) -> u8 { if x == 9 { 1 } else { 0 } }
MKT
cat > "$tmp/original/src/shades.spec.mkt" <<'MKT'
pub fn preview(x: u8) -> u8
    ensures result <= 1;
example preview(9) admits 1;
example preview(9) forbids 2;
MKT
cp -R "$tmp/original" "$tmp/test"
cat >> "$tmp/test/src/shades.mkt" <<'MKT'
#[test]
fn unseen_value() { assert preview(9) == 1; }
MKT
# The unmodified function passes the test. The constant fit misses 9.
"$MAKOTO_TOOLS/makoto-package" source "$tmp/test" > "$tmp/source"
"$MAKOTO_TOOLS/makoto-checked" < "$tmp/source" > "$tmp/original.c"
"${CC:-cc}" -std=c11 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST \
    -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/original.c" -o "$tmp/tests"
"$tmp/tests"
cp -R "$tmp/original" "$tmp/example"
echo 'example preview(7) forbids 0;' >> "$tmp/example/src/shades.spec.mkt"
cp -R "$tmp/original" "$tmp/array"
echo 'pub fn pair(x: u8) -> [u8; 2] { [x, 0] }' >> "$tmp/array/src/shades.mkt"
cat >> "$tmp/array/src/shades.spec.mkt" <<'MKT'
pub fn pair(x: u8) -> [u8; 2]
    ensures result[0] == x;
example pair(3) forbids [3, 1];
MKT
# Both finalists satisfy this deliberately weak contract. Only the tree
# satisfies the additional test on the held-out input.
cp -R "$tmp/test" "$tmp/retry"
sed 's/result <= 1/result <= 255/;s/forbids 2/admits 2/' \
    "$tmp/test/src/shades.spec.mkt" > "$tmp/retry/src/shades.spec.mkt"
echo '[[0,0],[1,0]]' > "$tmp/table.json"
echo '[[0,0],[1,1]]' > "$tmp/retry.json"
finish

fit() {
    sh "$here/learn.sh" "$tmp/$1" --examples "$tmp/table.json" --architecture constant \
        --as shades::preview --out "$tmp/out-$1" > "$tmp/log-$1" 2> "$tmp/err-$1"
}
refusal() {
    rc=0
    fit "$1" || rc=$?
    [ "$rc" -eq 1 ]
    [ ! -s "$tmp/log-$1" ]
    [ ! -e "$tmp/out-$1" ] && [ ! -L "$tmp/out-$1" ] || exit 1
    grep -q 'Makoto runtime check failed' "$tmp/err-$1"
    grep -q 'a package test or example failed for shades::preview' "$tmp/err-$1"
}
fit original & jobs="$jobs $!"
for name in test example array; do
    refusal "$name" & jobs="$jobs $!"
done
sh "$here/learn.sh" "$tmp/retry" --examples "$tmp/retry.json" \
    --as shades::preview --out "$tmp/out-retry" & jobs="$jobs $!"
finish
cmp "$tmp/original/src/shades.spec.mkt" "$tmp/out-original/src/shades.spec.mkt"
grep -q '"check":{"inputs":256,"contract":true,' "$tmp/out-original/learn.json"
grep -q '"choice":2,"choices":2,' "$tmp/out-retry/learn.json"
grep -q 'fn unseen_value()' "$tmp/out-retry/src/shades.mkt"
echo 'Checked package tests, scalar and array proposals, candidate retry and refusals before publication.'
