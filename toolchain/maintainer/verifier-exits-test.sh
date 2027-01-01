#!/bin/sh
# Check the predicate argument reader, frame checks and exit facts.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-frames-and-exits.XXXXXXXX")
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
    sed -n '/^fn arc_outer(/,/^}/p; /^fn arc_list_fact(/,/^}/p; /^fn arc_leaf_number(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_named_decl(/,/^}/p; /^fn arc_exit_index(/,/^}/p; /^fn arc_exit_fact(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_exit_tail(/,/^}/p; /^fn arc_pred_text(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_pred_decl(/,/^}/p; /^fn arc_pred_args(/,/^}/p' "$here/tools/derive.mkt"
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
test "${hash%% *}" = c8243e81d43f6ea1de8269f44cfc1bb2dd82844b9ed00caa7d00cf9b580a1fa4
# The arity, matching text and word-scanner contracts suffice for
# these three checks. Confirm that each modified body still proves.
for edit in 's/if i >= 6 || !arc_at/if !arc_at/' \
    's/if body.len() > defs.len()-p/if false/' \
    's/if b <= a || b >= goal/if b >= goal/'
do
    sed "$edit" "$work/source" > "$work/variant"
    if cmp -s "$work/source" "$work/variant"; then exit 1; fi
    "$bin/makoto-derive" inventory-full "$work/variant" > "$work/other"
    test -s "$work/other"
    if cmp -s "$work/archive" "$work/other"; then exit 1; fi
done
for edit in 's/if n > 32 { return false/if false { return false/' \
    's/ || end > defs.len() || end-p/ || end-p/' \
    's/ \&\& key.len() <= end-call//' \
    's/if pos.len() != 12/if pos.len() > 12/' \
    's/if stop >= goal/if false/g' \
    's/if pos\[4\] >= goal as u64/if false/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 422 predicate and exit goals, established three variants and rejected six mutations.'
