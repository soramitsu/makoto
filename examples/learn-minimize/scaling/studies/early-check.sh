#!/bin/sh
# Compare the first changed Q48 input with the published live controls.
# Requires the measurement environment from scaling/requirements.txt.
set -eu
case "$#:${1:-}" in
    0:) policies='sweep twins ninth fourlate crossing' ;;
    1:--pre-sweep) policies='continuation stalls plateau turns recall rebound rescue sweep' ;;
    *) echo "usage: early-check.sh [--pre-sweep]" >&2; exit 2 ;;
esac
unset PYTHONPATH
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-early-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/coco/build.sh"
coco_compile "$here" "$tmp"
sh "$here/historical.sh" traces "$tmp/traces"
sh "$here/historical.sh" path "$tmp/path"
for policy in $policies; do
    sh "$here/coco/solver.sh" "$seed" "$tmp/$policy.so" "$policy"
done
cd "$tmp"

capture() (
    side=$1
    library=$2
    # The trace reader expects the current first repeat. Normalize only
    # the label on the previous row, retaining every measurement.
    sed -n -e '1p' -e "/^$dimension,16,$instance,.*,$side,1,/ {
        s/,previous,1,/,current,1,/
        p
    }" archive > rows
    ./traces 5 > "$side.jobs"
    [ "$(wc -l < "$side.jobs")" -eq 1 ]
    ./coco-record values "$tmp/$library.so" < "$side.jobs" > values
    # Verify the initial and final costs, all five gaps and all three
    # threshold calls against this policy's own full-budget row.
    ./traces 6 > "$side.stream"
    head -c "$(((first-1)*8))" values > "$side.costs"

    # Independently record only through the first differing proposal.
    # The packet has five header words, two words per measurement, then
    # a row-major matrix of little-endian Q48 indices.
    sed "s/ $budget 0$/ $first 0/" "$side.jobs" > short
    ./coco-record trace "$tmp/$library.so" < short > packet
    start=$((40+16*first))
    width=$((dimension*8))
    [ "$(wc -c < packet)" -eq "$((start+width*first))" ]
    tail -c "+$((start+1))" packet > points
    [ "$(wc -c < points)" -eq "$((width*first))" ]
    head -c "$(((first-1)*width))" points > "$side.prefix"
    tail -c "$width" points > "$side.changed"
)

compare_pair() (
    previous=$1
    current=$2
    dimension=$3
    budget=$((dimension*16/5))
    shift 3
    old=$(sh "$here/historical.sh" revision "$previous")
    new=$(sh "$here/historical.sh" revision "$current")
    gzip -dc "$here/$current/weier-b.csv.gz" > archive
    while [ "$#" -gt 0 ]; do
        instance=$1
        first=$2
        shift 2
        echo "Checking $previous and $current on ${dimension}D instance $instance at call $first"
        capture previous "$previous"
        capture current "$current"
        cmp previous.jobs current.jobs
        cmp previous.costs current.costs
        cmp previous.prefix current.prefix
        if cmp -s previous.changed current.changed; then
            echo "Expected a different point at call $first" >&2
            exit 1
        else
            [ "$?" -eq 1 ] || exit 1
        fi
        ./path "$old" "$new" < previous.stream > changes
        printf '%s\n' "$first" | cmp - changes
        ./path "$new" "$old" < current.stream > reverse
        cmp changes reverse
    done
)

# After the two policy names and dimension, each pair gives the instance
# and first different input from the updated policy's README table.
if [ "${1:-}" = --pre-sweep ]; then
    compare_pair continuation stalls 640 1101 405 1129 385
    compare_pair stalls plateau 320 1297 65
    compare_pair stalls plateau 640 1202 133 1203 132 1209 133
    compare_pair plateau turns 640 1312 453 1370 99 1372 99 1379 453 1398 98
    compare_pair turns recall 640 1425 385 1505 473 1631 473 1633 473 \
        1669 453 1682 487 1695 473 1696 453
    compare_pair recall rebound 640 1707 555 1708 385 1781 385 1792 555
    compare_pair rebound rescue 320 1822 129 1845 129
    compare_pair rebound rescue 640 1830 385 1849 385 1850 385 1858 385
    # Both sweep tables, including the four previous misses at 4,096 calls.
    compare_pair rescue sweep 320 1916 193 2000 193 2068 193
    compare_pair rescue sweep 640 2126 73 1901 385 1907 385 1930 385 1942 133 \
        1943 385 1969 385 2080 385 2096 385 2111 385 2187 385
    echo "All 43 first changes and archived progress checks passed"
else
    # The ninth study reports call 129 under "Why the search stalled".
    compare_pair sweep twins 640 2271 116 2277 133
    compare_pair twins ninth 640 2347 129
    compare_pair ninth fourlate 640 2409 132 2454 521 2457 201 2459 521
    compare_pair fourlate crossing 640 2506 385 2527 385 2550 257 2554 235
    echo "All eleven first changes and archived progress checks passed"
fi
