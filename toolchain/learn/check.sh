#!/bin/sh
# Exercise the solver and example separately to stay within the seed's
# module limit. Compare the published results independently of elapsed time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-learn-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for mode in tests recovery-tests example-tests input-tests callback-tests current; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode"
    if [ "$mode" != current ]; then "$tmp/$mode"; fi
done
"$tmp/current" > "$tmp/summary"
cut -d, -f1,2,6,8,9 "$tmp/summary" > "$tmp/counts"
cmp "$tmp/counts" - <<'EXPECTED'
family,policy,hits_16,hits_64,mean_calls
distance128,adaptive,64,64,4.00
distance128,random,0,0,64.00
l1_3d,adaptive,10,64,23.45
l1_3d,random,0,1,63.69
rotated_2d,adaptive,29,64,21.03
rotated_2d,random,1,4,62.17
wells,adaptive,64,64,11.72
wells,random,5,12,57.25
needle,adaptive,0,0,64.00
needle,random,0,0,64.00
EXPECTED
reject() {
    status=0
    "$tmp/current" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^usage: minimize ' "$tmp/err"
}
reject --times
reject --ranges --times
reject --landscapes --times extra
reject --landscapes --part 8
reject --landscapes --part 0 extra
"$tmp/current" --ranges > "$tmp/ranges.csv"
gzip -dc "$root/examples/learn-minimize/scaling/regions/ranges.csv.gz" > "$tmp/archive"
cmp "$tmp/archive" "$tmp/ranges.csv"
