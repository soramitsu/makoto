#!/bin/sh
# Check the verifier's branch matching and equality substitution.
# The archive comes from a separately released five-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-branches.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
{
    echo 'mod files;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    sed -n '/^fn arc_at(/,/^fn arc_stops(/p' "$here/tools/derive.mkt" | sed '$d'
    sed -n '/^fn arc_find(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn arc_atom(/,/^}/p; /^fn arc_local(/,/^}/p; /^fn arc_outer(/,/^}/p' "$here/tools/derive.mkt"
    sed -n '/^fn rel_scrutinee(/,/^fn rel_outputs(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = 9a14ab8f86bb94914ecbfbf9a24c7ca9de6d13d403d41c6dccf29577beef4cc8
for edit in 's/if table.len() != 2049 || slot == 0 || slot > 2045 || table/if slot == 0 || slot > 2045 || table/' \
    's/expr.len()-p > 2/expr.len()-p > 1/' \
    's/invariant start <= p \&\& p <= s.len()/invariant p <= s.len()/' \
    's/else if from.len() > end-p/else if false/' \
    's/if end < p || end > facts.len()/if end > facts.len()/' \
    's/if end-p >= 2/if end-p >= 1/' \
    's/if expr.len() <= end-first/if true/' \
    's/if end == facts.len()/if false/' \
    's/if end < i || end >= s.len()/if end >= s.len()/' \
    's/if goal > s.len()/if false/' \
    's/ || goal-end < 8//' \
    's/ || binder > last//'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::rel_' "$work/err"
done
echo 'Reproduced all 308 branch goals and rejected twelve mutations.'
