#!/bin/sh
# usage: test.sh [EXECUTABLE]
# Compare the terms of each fixture word with those of the Python classes
# Effects (plain) and RuntimeEffects (runtime).
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${1:-$tmp/effect_rows}
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
for mode in plain runtime; do
    gzip -dc "$here/fixtures/$mode.words.gz" >"$tmp/words"
    gzip -dc "$here/fixtures/$mode.rows.gz" >"$tmp/expected"
    "$bin" "$tmp/words" "$mode" >"$tmp/rows"
    cmp "$tmp/rows" "$tmp/expected"
done
# A word that only the runtime rules support has other rows in plain mode.
"$bin" "$tmp/words" plain >"$tmp/rows"
if cmp -s "$tmp/rows" "$tmp/expected"; then exit 1; fi
code=0
"$bin" "$tmp/words" other >"$tmp/rows" 2>"$tmp/reason" || code=$?
test "$code" = 2
test ! -s "$tmp/rows"
echo 'instruction effects: ok'
finished=yes
