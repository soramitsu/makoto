#!/bin/sh
# Check that the spec functions cont, scalar_width and utf8_span in
# ../src/prost_utf8.spec.mkt still have the text of the standard library.
#   sh std_utf8_drift.sh [STD]
# STD is the string.spec.mkt to compare with, by default this checkout's.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [STD]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
copy=$here/../src/prost_utf8.spec.mkt
std=${1:-"$here/../../../std/text/src/string.spec.mkt"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prost-drift.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# From the first line of the function to the closing brace in column 0.
definition() {
    awk -v name="$2" '
        !open && $0 ~ "^(pub )?spec fn " name "[^A-Za-z0-9_]" { open = 1 }
        open { print }
        open && $0 == "}" { closed = 1; exit }
        END { exit !closed }
    ' "$1"
}
status=0
for name in cont scalar_width utf8_span; do
    if definition "$copy" "$name" > "$work/copy" && definition "$std" "$name" > "$work/std" &&
        cmp "$work/copy" "$work/std"; then
        echo "same $name ($(($(wc -c < "$work/copy"))) bytes)"
    else
        echo "$name differs or is missing."
        status=1
    fi
done
exit "$status"
