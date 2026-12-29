#!/bin/sh
# Check the verifier's array size, writer and readback statement builders.
# The archive comes from a separately released eleven-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arrays.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
# Compare against repeated addition for all 90 bounded pairs.
sed -n '/^fn arc_array_bytes(/,/^}/p' "$here/tools/derive.mkt" > "$work/input"
cat >> "$work/input" <<'MKT'
fn main() {
    let mut w: u64 = 0;
    while w <= 9
        decreases 10-w
    {
        let mut count: u64 = 0;
        let mut offset: u64 = 0;
        while count <= 8
            decreases 9-count
        {
            let size = arc_array_bytes(count, w);
            assert size == offset;
            offset += w;
            count += 1;
        }
        w += 1;
    }
}
MKT
for seed in makoto-seed makoto-checked;do
 "$bin/$seed" < "$work/input" > "$work/$seed.c" || { tail -3 "$work/$seed.c"|cut -c1-131;exit 1; }
 "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$work/$seed.c" -o "$work/$seed"
 "$work/$seed"
 echo "$seed PASS"
done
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
    sed -n '/^fn arc_find(/,/^}/p; /^fn arc_outer(/,/^}/p; /^fn arc_named_decl(/,/^}/p; /^fn arc_variants(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_atom(/,/^fn arc_field(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_pred_text(/,/^}/p; /^fn arc_pred_decl(/,/^}/p; /^fn arc_layout_widths(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_join_number(/,/^}/p; /^fn arc_writer_read(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_array_stride(/,/^fn arc_array_replay(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_load_rows(/,/^fn arc_load_replay(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = 52a086589dbb683f1d0ba658526dc70b49685ef0c3cb27e7d0c0b6b19d93e375
# The loop establishes the same bound without the local guard.
edit='s/if index >= 8/if false/'
sed "$edit" "$work/source" > "$work/variant"
if cmp -s "$work/source" "$work/variant"; then exit 1; fi
"$bin/makoto-derive" inventory-full "$work/variant" > "$work/other"
test -s "$work/other"
if cmp -s "$work/archive" "$work/other"; then exit 1; fi
for edit in 's/requires count <= 8 \&\& width <= 9/requires width <= 9/' \
    's/ensures result == count\*width/ensures result < count*width/' \
    's/if n > 120/if false/g' \
    '/invariant i <= limit/d' \
    '/^fn arc_array_size(/,/^}/s/if slot > 2045/if false/' \
    's/if count >= 128/if false/' \
    's/if prior < 10 || prior > count-10/if prior < 10/' \
    's/if end > s.len() || s.len()-end < 8/if false/' \
    's/if v\[18\] > v\[19\] || v\[19\] > s.len() as u64/if false/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced 890 array goals, proved one variant and rejected nine mutations.'
