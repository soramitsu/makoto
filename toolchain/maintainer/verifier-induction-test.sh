#!/bin/sh
# Check the verifier's induction declarations, source premises and nested calls.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-induction.XXXXXXXX")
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
    sed -n '/^fn arc_find(/,/^}/p; /^fn arc_named_decl(/,/^}/p; /^fn arc_atom(/,/^}/p; /^fn arc_list_fact(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_pred_text(/,/^}/p; /^fn arc_join_number(/,/^}/p; /^fn arc_fold_signature(/,/^}/p; /^fn arc_read_header(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_induction_guard(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_induction_calls(/,/^fn arc_induction_graph(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_induction_callback(/,/^fn arc_store_header(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = c7cafff285a3d4abbe32902b5ef36c02b283d9d4dcbde1d8296a10c37c2863e6
for edit in 's/if p < i || p >= s.len() || call.len() == 0 || p == 0/if p == 0/' \
    's/if head < 3 || head > s.len() || p > s.len() || name/if name/' \
    's/ || s.len()-name < 12//' \
    's/if mid >= s.len() { return false; }//' \
    's/if head >= s.len() || s.len()-head < 4 { return 0; }//' \
    's/ || number > 12//' \
    's/if a < i || a >= s.len() || call.len() == 0 || scanned/if scanned/' \
    's/if first >= s.len() || s.len()-first < 8 { return false; }//'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 510 induction reader goals and rejected eight mutations.'
