#!/bin/sh
# Run the writer tests, then compile the specialized rules a second time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/selfhost/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-writers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" writers "$tmp/write" "$tmp/tests"
"$tmp/tests"
"$tmp/write" --records > "$tmp/records"
diff -u "$here/expected.jsonl" "$tmp/records"
reject() {
    status=0
    "$tmp/write" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = 2 && test ! -s "$tmp/out" && grep -q '^usage: writers ' "$tmp/err"
}
reject
reject --source-extra
reject --records --source
reject ''
"$tmp/write" --source > "$tmp/code.mkt"
cat "$here/replay.mkt" >> "$tmp/code.mkt"
"$seed" < "$tmp/code.mkt" > "$tmp/code.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" -DMAKOTO_TEST "$tmp/code.c" -o "$tmp/replay"
"$tmp/replay"
