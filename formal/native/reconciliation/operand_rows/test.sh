#!/bin/sh
# usage: test.sh [EXECUTABLE]
# Decode the fixture words and compare each row with Capstone's operands.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${1:-$tmp/operand_rows}
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
gzip -dc "$here/fixtures/words.gz" >"$tmp/words"
gzip -dc "$here/fixtures/rows.gz" >"$tmp/expected"
"$bin" "$tmp/words" >"$tmp/rows"
cmp "$tmp/rows" "$tmp/expected"
printf 'abc' >"$tmp/short"
code=0
"$bin" "$tmp/short" >"$tmp/rows" 2>"$tmp/reason" || code=$?
test "$code" = 2
test ! -s "$tmp/rows"
echo 'instruction operands: ok'
finished=yes
