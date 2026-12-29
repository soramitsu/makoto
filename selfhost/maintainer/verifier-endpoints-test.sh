#!/bin/sh
# Check declaration spans, recursive call patterns and numeric ranges.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-endpoints.XXXXXXXX")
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
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'mod bundle;'
    echo 'mod witness;'
    echo 'use examples::out_text;'
    echo 'use files::put_decimal;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use bundle::bundle_at;'
    echo 'use witness::witness_unsigned;'
    sed -n '/^fn arc_at(/,/^fn arc_stops(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_intro(/,/^}/p; /^fn arc_find(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_atom(/,/^fn arc_expand(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_outer(/,/^}/p; /^fn arc_context_env(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_encoded_value(/,/^}/p; /^fn arc_encoded_pair(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_principal_call(/,/^}/p; /^fn arc_result_number(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_list_step(/,/^}/p; /^fn arc_list_fact(/,/^}/p; /^fn arc_guard_decl(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_range_value(/,/^fn arc_interval_context(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_numeric_output(/,/^}/p' "$here/tools/derive.mkt"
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
test "${hash%% *}" = d4fa63c2d4cd40f8059d20e056fd4dc36cfa87fc869df945ca8d5e7a0285e7a8
for edit in 's/if line < p || line > defs.len()/if line > defs.len()/' \
    's/= first > p;/= false;/' \
    's/if removed >= 128/if false/' \
    's/= first <= defs.len();/= true;/' \
    's/s.len() - source < 3/s.len() - source < 2/' \
    's/s.len() - left <= 7/s.len() - left <= 2/' \
    's/ || stop >= s.len() || entry/ || entry/' \
    's/s.len() - start < 13/s.len() - start < 12/' \
    's/ || key.len() > defs.len() - def { return false/ { return false/' \
    's/let n = b+7;/let n = b+9;/' \
    's/ || end >= defs.len() { return false/ { return false/' \
    's/ || end > defs.len() || arc_at/ || arc_at/' \
    's/b-op <= 5/b-op <= 3/' \
    's/ || stop >= s.len() || arc_outer/ || arc_outer/' \
    's/slot > 2045 || table/slot > 2046 || table/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 490 declaration and range goals and rejected fifteen mutations.'
