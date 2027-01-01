#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE [ENGINE]]
# Compare the effects of 97 words with their recorded SLEIGH p-code. The
# verdicts come from the Python comparison. Then audit two regions of 35
# and 9 words with three edits. The totals and the formulas are those of
# the Python audit. ENGINE is the output of ../pcode_effects/engine.sh.
# With it, the p-code is translated again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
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
if [ "$#" = 3 ]; then engine=$(CDPATH='' cd -- "$3" && pwd); fi
bin=${2:-$tmp/pcode_checks}
case $bin in /*) ;; *) bin=$PWD/$bin ;; esac
if [ "$#" = 1 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
for name in words translations verdicts image regions edits rows audit; do
    gzip -dc "$here/fixtures/$name.gz" >"$tmp/$name"
done
cd "$tmp"
if [ "$#" = 3 ]; then
    . "$here/../isa_checks/observe.sh"
    "$bin" requests words >asked
    sleigh asked again
    cmp again translations
    "$bin" sites image regions edits >asked
    sleigh asked again
    cmp again rows
    # Another model or another program must not be used.
    checked=$engine
    engine=$tmp/engine
    unused() {
        code=0
        sleigh asked other 2>reason || code=$?
        test "$code" = 1
        test ! -e other
        grep -Fxq "$1" reason
        rm -r "$engine"
    }
    cp -R "$checked" "$engine"
    echo >>"$engine/AARCH64.sla"
    unused 'different SLEIGH model'
    cp -R "$checked" "$engine"
    jq -c '.pspec = .translate' "$checked/engine.json" >"$engine/engine.json"
    unused 'different SLEIGH model'
    cp -R "$checked" "$engine"
    echo >>"$engine/translate"
    unused 'different SLEIGH program'
fi
compare() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" compare "$1" "$2" "$3"; }
# A difference has no counts in the Python answers.
compare words translations seen
sed 's/^\[1,.*/differs/' seen | cmp - verdicts

# A changed operation, address or register map must be noticed.
sed 's/"INT_ADD"/"INT_SUB"/' translations >changed
compare words changed rows2
if cmp -s seen rows2; then exit 1; fi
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

# The groups have 32 words at most, and every edit must differ.
audit() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" audit "$1" "$2" "$3" "$4" "$5"; }
audit image regions edits rows report
cmp report audit
sed 's/\(\["first",3,\)\([0-9]*\),[0-9]*/\1\2,\2/' edits >same
awk 'NR == 80 { kept = $0 } NR == 121 { $0 = kept } { print }' rows >unchanged
code=0
audit image regions same unchanged refused 2>reason || code=$?
test "$code" = 1
grep -q 'unobserved instruction edit' reason
sed 's/\(\["first",3,\)[0-9]*/\11/' edits >stale
code=0
audit image regions stale rows refused 2>reason || code=$?
test "$code" = 1
grep -q 'stale control' reason
test ! -e refused
echo 'p-code comparison: ok'
finished=yes
