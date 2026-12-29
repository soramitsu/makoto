#!/bin/sh
# Check the verifier's enum match plans and guard comparisons.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-matches.XXXXXXXX")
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
    sed -n '/^fn arc_atom(/,/^fn arc_field(/p; /^fn arc_variants(/,/^fn arc_match_cases(/p' "$here/tools/derive.mkt" | sed '/^fn arc_field(/d; /^fn arc_match_cases(/d'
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
test "${hash%% *}" = 330aab70a4262fb2fde99c540f16593f00cdc4e39f81e29377f92ab6ed466a6f
# The loop limit and word scanner still establish these memory bounds.
for edit in 's/if slot > 64/if false/' \
    's/if e >= end/if false/'
do
    sed "$edit" "$work/source" > "$work/variant"
    if cmp -s "$work/source" "$work/variant"; then exit 1; fi
    "$bin/makoto-derive" inventory-full "$work/variant" > "$work/other"
    test -s "$work/other"
    if cmp -s "$work/archive" "$work/other"; then exit 1; fi
done
for edit in 's/if x >= e || e >= end || end < 2 || end > s.len()/if end < 2 || end > s.len()/' \
    's/if op > s.len() || s.len()-op < 3 || rhs/if rhs/' \
    's/ || rhs > value || value > s.len()//' \
    's/if s.len()-right < 2/if false/' \
    's/if n >= 4/if false/' \
    's/if param > 64 || tag > 64 || input > 64 || outcome > 64/if false/' \
    's/if decl > s.len() || s.len()-decl < 3 || peer/if peer/' \
    's/if opt > s.len() || s.len()-opt < 10/if false/' \
    's/if ordinal >= 16/if false/' \
    's/if pos > 64/if false/' \
    's/if lo >= hi || hi > s.len() || arc_find/if arc_find/' \
    's/i = end+8;/i = i;/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 434 match and guard goals with two valid variants and twelve refusals.'
