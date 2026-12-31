#!/bin/sh
# Extract the actual verifier functions before loan lifting, so the
# identity is independent of unrelated offsets in the full source.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-template.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.mkt" | sed -n '/^pub fn out_byte(/,$p' > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in arc_at arc_find arc_pred_text; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/derive.mkt"
    done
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
test "${hash%% *}" = 2dcaccba017eb7fc7107c378db817ca90e85f77b38dff3d365f8d14219031c3e
# The stream includes seven function groups, then the sixteen examples
# as one group. These boundaries come from the independent S0 archive.
"$bin/makoto-derive" replay-stream "$work/source" > "$work/stream"
echo 'makoto-stream-replay/1 70 sha256:1de7a1a7bd3b9cb171e461166e010c49f286309cdc5c7ccaccee01431c72a6f5' | cmp - "$work/stream"
for edit in 's/j < i || j > text.len()/j < i/' \
    's/j < i || j > text.len()/j > text.len()/' \
    's/ || text\[j+1\] > 112//' \
    's/ || text\[j+1\] < 97//' \
    's/if spans.len() != 32/if spans.len() == 0/' \
    's/2 \* (text/3 * (text/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    for mode in inventory-full replay-stream; do
        rc=0
        "$bin/makoto-derive" "$mode" "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
        test "$rc" -eq 1
        test ! -s "$work/bad"
        grep -q '^Cannot establish main::arc_pred_text#' "$work/err"
    done
done
echo 'Predicate template reconstruction passed all 70 goals and six mutation checks.'
