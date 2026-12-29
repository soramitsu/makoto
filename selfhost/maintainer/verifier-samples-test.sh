#!/bin/sh
# Check the verifier's sample shapes, field offsets and rejected layouts.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-samples.XXXXXXXX")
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
    sed -n '/^fn arc_at(/,/^fn arc_stops(/p; /^fn arc_intro(/,/^fn arc_project(/p' "$here/tools/derive.mkt" | sed '/^fn arc_stops(/d; /^fn arc_project(/d'
    sed -n '/^fn arc_find(/,/^}/p; /^fn arc_outer(/,/^}/p; /^fn arc_named_decl(/,/^}/p; /^fn arc_range_names(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_atom(/,/^fn arc_field(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_variants(/,/^}/p; /^fn arc_pred_text(/,/^}/p; /^fn arc_pred_decl(/,/^}/p; /^fn arc_join_number(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_sample_leaf(/,/^fn arc_sample_count(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_fold_signature(/,/^}/p; /^fn arc_success_payload(/,/^}/p; /^fn arc_variant_slot(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_rejection_layout(/,/^}/p; /^fn arc_rejection_test(/,/^}/p; /^fn arc_shift_factor(/,/^}/p; /^fn arc_literal_layout(/,/^}/p' "$here/tools/derive.mkt"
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
test "${hash%% *}" = aab041a4eca356cdb210789ce5a2ef5fbc2419c5333de44211c51c3cd9b69a8f
for edit in 's/if writes >= 128/if false/' \
    's/while count <= 16 \&\& i < end \&\& end <= s.len()/while count <= 16 \&\& i < end/' \
    's/count += 1;/count = count;/g' \
    's/lo > hi || hi > defs.len() || bytes_equal/bytes_equal/' \
    's/ || x >= y || y > s.len() || goal > s.len()/ || goal > s.len()/' \
    's/ || goal-b < 8//' \
    's/ || slot >= table.len() || table.len()-slot < 2//g' \
    's/if end-left <= 5 || s/if s/' \
    's/if stop > b || b-stop/if b-stop/' \
    's/if q >= b || b-q <= 3 || !arc_at/if !arc_at/' \
    's/if last <= ty || last-ty >= b-(q+3)/if false/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 560 sample and layout goals and rejected eleven mutations.'
