#!/bin/sh
# Run a harness with AddressSanitizer and UndefinedBehaviorSanitizer on some of
# its records.
#   sh sanitize.sh HARNESS HEAD REFUSAL STEP RECORDS LINES
# HARNESS is the package. It reads records and prints a line for each. LINES are
# the right ones. src/main.mkt explains the choice and the other arguments. BIN
# selects the Makoto tools.
set -eu
export LC_ALL=C
if [ "$#" -ne 6 ]; then
    echo "usage: $0 HARNESS HEAD REFUSAL STEP RECORDS LINES" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sample.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$bin/makoto-package" build "$here" > "$work/sample.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/sample.c" -o "$work/sample"
"$work/sample" "$2" "$3" "$4" "$5" "$6" "$work/records" "$work/lines" > "$work/count"
"$bin/makoto-package" build "$1" > "$work/harness.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type -fsanitize=address,undefined -fno-sanitize-recover=all \
    "$work/harness.c" -o "$work/harness"
"$work/harness" < "$work/records" > "$work/found"
cmp "$work/lines" "$work/found"
echo "the sanitized build matched $(cat "$work/count")"
