#!/bin/sh
# Check slice reference tables, read sites and closed record fields.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-leaves.XXXXXXXX")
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
    sed -n '/^fn arc_outer(/,/^}/p; /^fn arc_measured_value(/,/^}/p; /^fn arc_measures(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_slice_literal(/,/^fn arc_slice_context(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_same_read(/,/^}/p; /^fn arc_next_read(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_leaf_number(/,/^fn arc_leaf_rows(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_variants(/,/^fn arc_match_guard(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = b1f4077defa3eb86269ab8eea92575ee896dc0bb84ca19719356226af0265966
for edit in 's/if slot > 2045 { return false/if slot > 2048 { return false/' \
    's/ || decl > 2045//' \
    's/if i < a || work >= 480/if work >= 480/' \
    's/if p >= 8192 || slot/if p > 8192 || slot/' \
    's/ || end > 8192//' \
    's/if i > 640/if i > 641/' \
    's/ || stop > 8192//' \
    's/ || s.len()-goal <= 4//' \
    's/ || right > s.len()//' \
    's/ || head.len() < 2//' \
    's/ || end-(ty+3) > defs.len()-a//' \
    's/ || right > 64-left//' \
    's/if prev > defs.len()/if false/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 630 slice and record goals and rejected thirteen mutations.'
