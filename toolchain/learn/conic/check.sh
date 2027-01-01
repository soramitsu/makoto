#!/bin/sh
# Rerun the conic tests and the recorded sampler comparisons. The checks of
# the learner itself are in ../plane/check.sh.
# check.sh [SEED]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conic-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
for mode in study study-tests; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
finish
"$tmp/study-tests"

"$tmp/study" > "$tmp/grid.csv" & jobs="$jobs $!"
"$tmp/study" --holdout > "$tmp/holdout.csv" & jobs="$jobs $!"
"$tmp/study" --paths > "$tmp/paths.csv" & jobs="$jobs $!"
finish

# Every row for the 32 by 32 grids matched an independent brute-force search
# over all centers, forms and cutoffs. The byte grids share the same code.
[ "$(cksum < "$tmp/grid.csv")" = '125644248 126383' ]
[ "$(cksum < "$tmp/holdout.csv")" = '985078962 11825' ]
[ "$(cksum < "$tmp/paths.csv")" = '1346493149 6880' ]
# All 32 other byte functions are learned exactly, and one needs 51 probes.
awk -F, '$5 == 64 && $4 == "active" {
        n++; if ($7 != "agreement" || $9 != 0) exit 1
        if ($6 > 48) { more++; if ($6 != 51) exit 1 }
    } END { if (n != 32 || more != 1) exit 1 }' "$tmp/holdout.csv"
# First exact prefix for each function in examples/learn-conic.
awk -F, 'NR > 1 && $NF == 0 && !($1 in seen) { seen[$1] = 1; print $1, $2 }' "$tmp/paths.csv" > "$tmp/first"
cmp "$tmp/first" - <<'FIRST'
disk 38
ellipse 35
rotated 34
saddle 41
FIRST

status=0
"$tmp/study" --unknown > "$tmp/refused" 2>&1 || status=$?
[ "$status" -eq 2 ]
grep -q usage "$tmp/refused"
echo "conic samplers match"
