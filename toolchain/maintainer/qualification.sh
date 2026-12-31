#!/bin/sh
# Print a candidate qualification for a previously verified, immutable
# S0 package. All four checks must agree before any output is published.
set -eu
if [ "$#" != 3 ] && [ "$#" != 4 ]; then
    echo "usage: $0 PACKAGE ARTIFACT_NAME OFUDA_ID [OBSERVER_STATEMENTS_BIN]" >&2
    exit 2
fi
pkg=$1
artifact=$pkg/target/release/$2
pin=$3
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
bin=${BIN:-$here/../target/toolchain}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualification.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$1")
    else
        sum=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${sum%% *}"
}
# The supplied pin must be established independently of this script.
# Regenerate the list directly from the driver's frozen input. Compare
# the optional reference first. The authenticated release still has to
# match every definition, statement, id, order and goal count.
"$bin/makoto-package" lock "$pkg" > "$work/lock"
"$bin/makoto-package" locked "$pkg" "$work/lock" > "$work/input"
statements=$work/statements
"$bin/makoto-derive" inventory "$work/input" > "$statements"
if [ "$#" = 4 ]; then cmp "$4" "$statements" >&2; fi
"$bin/makoto-claims" verify "$artifact.ofuda" "$pin" "$artifact" \
    "$artifact.evidence" "$pkg" "$statements" >&2
# Replay every witness, including the compiler's arithmetic case splits
# and the package driver's resolver bounds, before issuing a pin.
"$bin/makoto-derive" replay-complete-v36 "$artifact.ofuda" "$pin" "$artifact" \
    "$artifact.evidence" "$pkg" >&2
# One NUL follows the definitions and two follow each id-statement pair.
fields=$(tr -cd '\000' < "$statements" | wc -c)
[ "$fields" -gt 1 ] && [ "$((fields % 2))" -eq 1 ] || exit 1
# The default inventory and complete receipt replay use statement profile 2.
printf 'makoto-qualified-statements/2\ninput %s\nstatements %s\ncount %s\n' \
    "$(digest "$work/input")" "$(digest "$statements")" "$(((fields - 1) / 2))" > "$work/candidate"
"$bin/makoto-derive" qualified "$work/input" "$work/candidate" >&2
cat "$work/candidate"
