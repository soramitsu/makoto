#!/bin/sh
# Usage: sh check.sh SEED TOOLS
# TOOLS is the output directory of learn/compare_command/build.sh.
set -eu
[ "$#" = 2 ] || { echo 'usage: check.sh SEED TOOLS' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
compare=$here/../../compare_command
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-pairs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "pair_checks: $*" >&2; exit 1; }

# The unit suite includes lcmp_lean's nested option payload load, store and
# both tag operations. The pair suite covers changed programs, helper costs,
# deadlines, observations, refinements in both directions and Lean fragments.
"$2/tests" > "$tmp/units" 2>&1 || { cat "$tmp/units" >&2; fail 'unit tests failed'; }
sh "$compare/pairs.sh" "$2/engine"

sh "$here/../../../build-tool.sh" "$1" "$here/main.mkt" "$tmp/check" --std 'bytes fs file_args json' --
for name in paired strides fixed jumps projected option; do
    "$2/engine" lean "$compare/pairs/$name.json" test::left test::right "$tmp/$name.lean" > "$tmp/$name.json"
    "$tmp/check" "$name" "$tmp/$name.lean" "$tmp/$name.json" || fail "$name has a different text or report"
done
"$2/engine" lean "$compare/pairs/paired.json" test::left test::right "$tmp/again.lean" > "$tmp/again.json"
cmp "$tmp/paired.lean" "$tmp/again.lean"
cmp "$tmp/paired.json" "$tmp/again.json"
"$2/engine" traced "$compare/pairs/projected.json" test::left test::right "$tmp/steps" > "$tmp/trace"
"$tmp/check" traced "$tmp/steps" || fail 'missing call in the first cut'

# Test the distinctions that a search for isolated fragments would miss.
refuse() {
    status=0
    "$tmp/check" "$@" || status=$?
    [ "$status" = 1 ] || fail "wrong verdict for changed $1"
}
sed 's/"status":"pending"/"status":"proved"/' "$tmp/option.json" > "$tmp/changed"
refuse option "$tmp/option.lean" "$tmp/changed"
{ cat "$tmp/fixed.lean"; printf '\n'; } > "$tmp/changed"
refuse fixed "$tmp/changed" "$tmp/fixed.json"
{ echo 'theorem check1'; cat "$tmp/jumps.lean"; } > "$tmp/changed"
refuse jumps "$tmp/changed" "$tmp/jumps.json"
{ printf '\n'; cat "$tmp/steps"; } > "$tmp/changed"
refuse traced "$tmp/changed"
echo 'Six Lean questions, repeat generation, first call history and four negative controls passed'
