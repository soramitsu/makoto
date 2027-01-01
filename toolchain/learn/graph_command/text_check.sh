#!/bin/sh
# Compare drawn bodies with recorded packages.
#   text_check.sh COMPILER [PROGRAM]
# recorded/NAME.case has the packed model of a report that kamotsu wrote at
# revision 48cecfbf, as text_main.mkt reads it. recorded/NAME.FORM has the
# size of the chosen trial in that report, then the body of the function that
# it published, with its braces. FORM is the selected optimization.
set -eu
if [ "$#" != 1 ] && [ "$#" != 2 ]; then echo "usage: text_check.sh COMPILER [PROGRAM]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/graph-text.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
program=${2:-$tmp/text}
if [ "$#" = 1 ]; then
    sh "$here/text_build.sh" "$1" "$program" "$tmp/tests"
    "$tmp/tests"
fi
count=0
failed=0
for want in "$here"/recorded/*; do
    case "$want" in *.case) continue ;; esac
    [ -f "$want" ] || { echo "no recorded bodies" >&2; exit 1; }
    form=${want##*.}
    count=$((count+1))
    if "$program" "${want%.*}.case" "$form" > "$tmp/out" 2> "$tmp/err" && cmp -s "$want" "$tmp/out"; then continue; fi
    failed=$((failed+1))
    echo "different body: ${want##*/}"
    cat "$tmp/err"
    diff "$want" "$tmp/out" | head -20 || :
done
if [ "$failed" != 0 ]; then echo "$failed of $count bodies differ" >&2; exit 1; fi
echo "Graph and sequence bodies: $count recorded forms passed"
