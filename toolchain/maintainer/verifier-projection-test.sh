#!/bin/sh
# Check the verifier's binder projection and its source-span guards.
# The archive comes from a separately released nine-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-projection.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn put_decimal(/,/^}/p' "$here/tools/files.mkt" >> "$pkg/src/files.mkt"
sed -n '/^pub fn put_decimal(/,/^example put_decimal.*forbids true;/p' "$here/tools/files.spec.mkt" >> "$pkg/src/files.spec.mkt"
sed -n '/^pub fn bundle_at(/,/^}/p' "$here/tools/bundle.mkt" > "$pkg/src/bundle.mkt"
sed -n '/^pub fn bundle_at(/,/^example bundle_at.*forbids 93;/p' "$here/tools/bundle.spec.mkt" > "$pkg/src/bundle.spec.mkt"
sed -n '/^pub fn witness_unsigned(/,/^}/p' "$here/tools/witness.mkt" > "$pkg/src/witness.mkt"
sed -n '/^pub fn witness_unsigned(/,/^example witness_unsigned.*forbids 0;/p' "$here/tools/witness.spec.mkt" > "$pkg/src/witness.spec.mkt"
{
    echo 'mod files;'
    echo 'mod bundle;'
    echo 'mod witness;'
    echo 'use files::put_decimal;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use bundle::bundle_at;'
    echo 'use witness::witness_unsigned;'
    sed -n '/^fn arc_at(/,/^fn arc_graph(/p' "$here/tools/derive.mkt" | sed '$d'
    echo 'fn main() {}'
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = 4f2fcc4fc69c96f6421dce191f6c063a3a604cd067023d2235c7e07847f1e347
for edit in 's/s.len() - result >= 4/s.len() - result >= 5/' \
    's/s.len() - result >= 8/s.len() - result >= 9/' \
    's/result - name > 3/result - name > 4/' \
    's/if pos > s.len() || word.len() > s.len() - pos/if pos > s.len()/' \
    's/if pos >= s.len() { return pos; }/if pos >= s.len() { return 0; }/' \
    's/invariant pos <= i \&\& i <= s.len()/invariant i <= s.len()/' \
    's/ensures pos <= result/ensures pos < result/' \
    's/word.len() <= s.len() - pos/word.len() < s.len() - pos/' \
    's/slot > 2045 { return 0/slot > 2048 { return 0/' \
    's/ || depth > 128//' \
    's/ || end > expr.len() || arc_integer/ || arc_integer/' \
    's/ || end >= s.len() { return 0/ { return 0/' \
    's/s.len() - end < 8/s.len() - end < 4/g' \
    's/ || b > s.len() || emitted/ || emitted/' \
    's/ || end > s.len() || s.len() - end < 8/ || s.len() - end < 8/' \
    's/if emitted >= 128/if emitted == 128/' \
    's/slot > 2045 || table/slot > 2050 || table/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 363 projection goals and rejected seventeen incorrect guards.'
