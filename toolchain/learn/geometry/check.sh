#!/bin/sh
# Rerun the geometry tests and the recorded comparisons of ways to choose
# and fit labels. The checks of the learner itself are in ../plane/check.sh.
# check.sh [SEED]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-geometry-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
for mode in study study-tests; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
finish
"$tmp/study-tests"

families='axis diagonal tilt stripe fold corner unlisted positive new_band wide_band disk cut spike'
for name in $families; do "$tmp/study" "$name" > "$tmp/$name" & jobs="$jobs $!"; done
"$tmp/study" --prefixes > "$tmp/prefixes" & jobs="$jobs $!"
"$tmp/study" --feedback > "$tmp/feedback" & jobs="$jobs $!"
finish
for name in $families; do cat "$tmp/$name"; done > "$tmp/families"

# Every row matched an independent implementation of both samplers and all
# three fitters.
[ "$(cksum < "$tmp/families")" = '2871452629 3745' ]
[ "$(cksum < "$tmp/prefixes")" = '574104496 3505' ]
[ "$(cksum < "$tmp/feedback")" = '3130259775 339' ]
# The 32 by 32 results that ../../../examples/learn-geometry describes.
grep -qx 'diagonal,active_geometry,13,62,800,13,62,0,5,0,0' "$tmp/families"
grep -qx 'stripe,active_geometry,12,31,372,12,31,0,2,0,0' "$tmp/families"
grep -qx 'disk,active_geometry,16,15,240,16,0,3152,0,0,0' "$tmp/families"
# No search that ended in agreement was wrong, except on the lone point.
awk -F, '$1 != "spike" && $10 != 0 { exit 1 }' "$tmp/families"
# The first exact prefix of each search, and the last wrong one.
awk -F, 'NR > 1 { if ($5 > 0) wrong[$1] = $3; else if (!($1 in exact)) { exact[$1] = $3; names[++n] = $1 } }
    END { for (i = 1; i <= n; i++) print names[i], exact[names[i]], wrong[names[i]] }' "$tmp/prefixes" > "$tmp/first"
cmp "$tmp/first" - <<'FIRST'
diagonal 11 10
stripe 15 14
tilt 11 14
slope 18 17
band 19 18
thin 26 25
FIRST

status=0
"$tmp/study" --unknown > "$tmp/refused" 2>&1 || status=$?
[ "$status" -eq 2 ]
grep -q usage "$tmp/refused"
echo "geometry samplers and fitters match"
