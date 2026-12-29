#!/bin/sh
# Check the verifier's tree signatures, joined fields and contract readers.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-trees.XXXXXXXX")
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
    sed -n '/^fn arc_find(/,/^}/p; /^fn arc_outer(/,/^}/p; /^fn arc_named_decl(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_atom(/,/^fn arc_field(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_pred_text(/,/^}/p; /^fn arc_join_number(/,/^}/p; /^fn arc_fold_signature(/,/^}/p; /^fn arc_bytes_domain(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_tree_signature(/,/^fn arc_tree_prefix(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_owned_input(/,/^fn arc_owned_text(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_span_row(/,/^}/p; /^fn arc_prefix_record(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_joined_types(/,/^fn arc_joined_rows(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_contract_read(/,/^fn arc_contract_form(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_contract_count(/,/^fn arc_contract_replay(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = 5b33b408c333a01c6335b884600ecc78b7d86748532e46dd78a73a35393820b0
for edit in 's/if f == 0 || !arc_at(\&defs, f, b" (x0_")/if f == 0/' \
    's/if end <= x+3 || !arc_at(\&defs, end, b" : MakotoPkg.m_")/if end <= x+3/' \
    's/if b >= defs.len() || defs\[b\] != 32/if false/' \
    's/if y <= j+5 || !arc_at(\&defs, y, b" : ")/if y <= j+5/' \
    's/ || second > b || b-second/ || b-second/' \
    's/if offset >= s.len() || s.len()-offset < 3/if false/' \
    's/if tail >= b || b > s.len() || arc_outer/if tail >= b || arc_outer/' \
    's/if k == 0 { return false; }/if false { return false; }/' \
    's/ || read > 2041 || read+4/ || read+4/' \
    's/ || table\[0\] > 385 || a >= b/ || a >= b/' \
    's/if kind < 2 || kind > 3/if false/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced 594 tree and contract goals and rejected eleven mutations.'
