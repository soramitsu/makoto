#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE [ENGINE]]
# Compare the effects of 97 words with their recorded SLEIGH p-code. The
# verdicts come from the Python comparison. ENGINE is the output of
# ../pcode_effects/engine.sh. With it, the p-code is translated again.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE [ENGINE]]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${2:-$tmp/pcode_checks}
if [ "$#" = 1 ]; then
    sh "$here/../../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
for name in words translations verdicts; do
    gzip -dc "$here/fixtures/$name.gz" >"$tmp/$name"
done
cd "$tmp"
if [ "$#" = 3 ]; then
    "$bin" requests words >asked
    "$3/translate" "$3/AARCH64.sla" <asked | cmp - translations
fi
compare() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" compare "$1" "$2" "$3"; }
# A difference has no counts in the Python answers.
compare words translations rows
sed 's/^\[1,.*/differs/' rows | cmp - verdicts

# A changed operation, address or register map must be noticed.
sed 's/"INT_ADD"/"INT_SUB"/' translations >changed
compare words changed rows2
if cmp -s rows rows2; then exit 1; fi
sed '77s/\["ram",4294967296,4\]/["ram",4294967300,4]/' translations >moved
compare words moved rows3
test "$(sed -n 1p rows3)" = '"wrong fetch"'
sed '1s/8\]/4]/' translations >narrow
sed '2d' translations >missing
sed '$d' translations >short
for other in narrow missing short; do
    code=0
    compare words "$other" refused 2>reason || code=$?
    test "$code" = 1
    test ! -e refused
done
echo 'p-code comparison: ok'
finished=yes
