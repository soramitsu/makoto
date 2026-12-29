#!/bin/sh
# Check the verifier's storage layout, width declarations and profile numbers.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-framing.XXXXXXXX")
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
    sed -n '/^fn arc_find(/,/^}/p; /^fn arc_named_decl(/,/^}/p; /^fn arc_pred_text(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_store_header(/,/^}/p; /^fn arc_store_width(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^pub fn profile_number(/,/^}/p' "$here/tools/renderer.mkt" | sed 's/^pub fn /fn /'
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
test "${hash%% *}" = ede0af0b26cee88759598553b04e5d65a782d8e87569a0f1232a993703c8eb89
# A successful match at start+12 also establishes the precondition
# for the word scanner's upper bound.
sed 's/ || last > s.len()//' "$work/source" > "$work/variant"
if cmp -s "$work/source" "$work/variant"; then exit 1; fi
"$bin/makoto-derive" inventory-full "$work/variant" > "$work/other"
test -s "$work/other"
if cmp -s "$work/archive" "$work/other"; then exit 1; fi
for edit in 's/if revision > 99 { return 0; }//' \
    's/if mode.len() <= family.len()/if mode.len() < family.len()/' \
    's/if digit < 48 || digit > 57/if digit > 57/' \
    's/if start >= last || last > s.len() || last-start <= 15/if last <= start+15/' \
    's/ || table.len() != 2049//' \
    's/ || table\[0\] > 33//' \
    's/ || table\[0\] < 25//'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
echo 'Reproduced all 253 storage and profile goals with one valid variant and rejected seven mutations.'
