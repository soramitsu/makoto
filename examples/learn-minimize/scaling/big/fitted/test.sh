#!/bin/sh
# The fixture digest binds the source, contracts, thresholds and both
# training samples for every family and legal dimension at case zero.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fitted-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
kamotsu=${KAMOTSU:-kamotsu}
kamotsu=$(command -v "$kamotsu")
case $kamotsu in /*) ;; *) kamotsu=$PWD/$kamotsu ;; esac
"$kamotsu" --package "$tmp" build >&2
cd "$tmp"
driver=$tmp/target/debug/guide_trial
families=quadratic,distance,asymmetric,waves,steps,penalty,rotated,crossed,parabola,needle
"$driver" 0 "$families" 1 > plan
[ "$(wc -l < plan)" -eq 27 ]
if "$driver" 0 rotated,unknown 1 > /dev/null; then exit 1; fi
which=holdout tolerance=0.05
mkdir -p package/src
expected=1
while read -r ordinal family dim instance; do
    [ "$ordinal" -eq "$expected" ]
    expected=$((expected+1))
    . "$here/prepare.sh"
    cat package/src/model.mkt package/src/model.spec.mkt targets
    run 4 fitted-16
    run 4 fitted-64
done < plan > reference
shasum -a 256 -c <<'HASH'
24449cb4591455d4a83e3088c4c21773c9520e021c8e722d5efa24800eab12e4  reference
HASH
family=needle dim=3 instance=0
if run 3 invalid > /dev/null; then exit 1; fi
: > observations
: > learned
run 5 fitted-16 0 2 > failed
grep -q '^needle,3,0,99%,fitted-16,none,16,' failed
if run 5 default 1 0 > /dev/null; then exit 1; fi
if run 5 default 1 2 > /dev/null; then exit 1; fi
# Use a real fit, then change one independently evaluated cost.
"$here/trial.sh" "$tmp" "$kamotsu" holdout 0.05 28 quadratic 1 0
[ "$(wc -l < 28/trials.csv)" -eq 8 ]
cd 28
grep -q '"observations"' observations
"$driver" 5 quadratic 1 0 fitted-64 1 0 > accepted
tail -1 trials.csv | cmp - accepted
sed -E 's/("value"[[:space:]]*:[[:space:]]*)"-?[0-9]+"/\1"999999999"/g' observations > changed
if cmp -s observations changed; then echo 'ineffective cost change' >&2; exit 1; fi
mv changed observations
if "$driver" 5 quadratic 1 0 fitted-64 1 0 > /dev/null; then exit 1; fi
echo 'fitted-guide fixture, cost and missing-model checks passed'
