#!/bin/sh
# Pass the front end built with KEEP=DIR sh toolchain/front/check.sh SEED makotoc.
set -eu
[ "$#" -eq 2 ] || { echo 'usage: loops-check.sh SEED MAKOTOC' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/proof-loops.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp" XDG_CACHE_HOME="$tmp/cache"
sh "$here/core-build.sh" "$1" "$here/lproof_loops.mkt" "$tmp/loops"
front=$2
set -- unrolled10 unrolled01 unrolled22 three nested0 nested1 pipeline0 pipeline1
sh "$here/fixtures.sh" "$tmp" "$front" "$@" step6a
for name do
    "$tmp/loops" "$name" "$tmp/$name.core" || { echo "loop replay failed for $name" >&2; exit 1; }
done

reject() {
    status=0
    "$tmp/loops" "$1" "$tmp/$2.core" 2>"$tmp/error" || status=$?
    [ "$status" -eq 1 ] && [ "$(cat "$tmp/error")" = "$1 exact row $3 failed" ] ||
        { echo "loop replay missed the change from $1 to $2" >&2; exit 1; }
}
# The second copy writes the initial byte again on the two-step input.
reject unrolled01 step6a 2
# With an empty second slice, only the flat pipeline adds seven.
reject pipeline0 pipeline1 1
reject pipeline1 pipeline0 1
echo 'Loop replay passed for 130 interpreter calls and rejected three changes'
