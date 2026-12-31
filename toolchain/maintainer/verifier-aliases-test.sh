#!/bin/sh
# Check the verifier's alias expansion and its source-span guards.
# The archive comes from a separately released five-file package.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aliases.XXXXXXXX")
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
    sed -n '/^fn arc_atom(/,/^fn arc_boolean_case(/p' "$here/tools/derive.mkt" | sed '$d'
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
test "${hash%% *}" = a6b92296248415980f43414196b81a24f890053bcf7b69c66b9f3ca241811b97
for edit in 's/ || end >= s.len() { return 0/ { return 0/' \
    's/s.len() - p > 1 \&\& (s\[p\]/s.len() - p > 0 \&\& (s[p]/' \
    's/s.len() - i > 2/s.len() - i > 1/' \
    's/operand || s.len() - i < 4/operand || s.len() - i < 3/' \
    's/p = owner + 6/p = owner + 7/' \
    's/stop - end > 6/stop - end > 3/' \
    's/invariant begin <= i \&\& i <= b/invariant i <= b/' \
    's/= head < stop;/= head != stop;/' \
    's/fuel - 1, /fuel - 2, /' \
    's/ || end > s.len() || s\[end-1\]/ || s[end-1]/' \
    's/s.len() - source < 3/s.len() - source < 2/' \
    's/s.len() - i <= 5/s.len() - i <= 3/' \
    's/if depth >= s.len()/if false/' \
    's/s.len() - stop > 2/s.len() - stop > 1/' \
    's/if j == 0 || j >= s.len()/if j >= s.len()/' \
    's/ || begin > j//' \
    's/= begin <= s.len();/= true;/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
echo 'Reproduced all 256 alias goals and rejected seventeen incorrect guards.'
