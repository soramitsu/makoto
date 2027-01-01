#!/bin/sh
# Compare the pinned Edwards library with exact integers and another curve.
#   sh compare.sh PACKAGE
# PACKAGE is the trial export of curve25519_dalek. The comparison runs on a copy
# of its module with the accessors of access.mkt. BIN names the toolchain
# directory. CHECKED=1 checks every contract while the comparison runs, which is
# much slower. Otherwise the copy has no contracts (../../plain.awk).
set -eu
[ "$#" = 1 ] || { echo "usage: compare.sh PACKAGE" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
compiler=$bin/makoto-seed
[ "${CHECKED:-0}" != 1 ] || compiler=$bin/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-edwards.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/pins" <<'PINS'
901d163c54402a68e375144bb09861931c11d3db1092272bd0f984affddd648d  edwards.mkt
92d0cc15e260f15ca9bb54d8dfa82a06d5c94c25eee8a2b09eef9c7126972924  edwards.spec.mkt
PINS
cp "$1/src/edwards.mkt" "$1/src/edwards.spec.mkt" "$tmp/"
(cd "$tmp" && shasum -a 256 -c pins > pinned) || { echo "compare.sh: other Edwards sources than the pinned ones" >&2; exit 1; }
tests=$(sed -n '/^#\[test\]$/,$p' "$tmp/edwards.mkt")
bodies=$(printf '%s\n' "$tests" | grep -c '^#\[test\]$')
conditions=$(printf '%s\n' "$tests" | grep -c '^    assert ')
[ "$bodies $conditions" = "7 9" ] || { echo "compare.sh: unexpected test scope" >&2; exit 1; }
if [ "${CHECKED:-0}" != 1 ]; then
    awk -f "$here/../../plain.awk" "$tmp/edwards.mkt" > "$tmp/plain"
    mv "$tmp/plain" "$tmp/edwards.mkt"
fi
cat "$here/access.mkt" >> "$tmp/edwards.mkt"
sh "$root/toolchain/build-tool.sh" "$compiler" "$here/compare.mkt" "$tmp/compare" --tests "$tmp/tests" \
    --std "bytes sha256 sha512" -- "$here/reference" "$here/cases" "$tmp/edwards"
"$tmp/tests"
echo "All $bodies test bodies passed ($conditions conditions evaluated at runtime)"
"$tmp/compare"
