#!/bin/bash
# The solver comparison runs offline. A full study also needs the Python
# environment from scaling/requirements.txt and the package readers.
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONPATH
case "$#" in
    0) offline=0 ;;
    1) [ "$1" = --solver-only ] || exit 2; offline=1 ;;
    *) exit 2 ;;
esac
root=$(cd ../../.. && pwd -P)
export MAKOTO_SEED=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
build=$root/toolchain/learn/build.sh
previous=$(pwd -P)/regions/previous.mkt
work=$(mktemp -d)
printf 'Measurements in %s\n' "$work"
for version in previous current
do
    sh "$build" "$MAKOTO_SEED" "$work/$version" "$version"
    sh "$root/toolchain/learn/curves.sh" "$work/$version" > "$work/landscapes-$version.csv"
    "$work/$version" --ranges > "$work/ranges-$version.csv"
done
gzip -dc ranges/trials.csv.gz | cmp - "$work/ranges-previous.csv"
gzip -dc regions/ranges.csv.gz | cmp - "$work/ranges-current.csv"
for version in previous current
do
    file=landscapes
    if [ "$version" = previous ]; then file=landscapes-previous; fi
    cut -d, -f1-12 "$work/landscapes-$version.csv" > "$work/$file-counts.csv"
    gzip -dc "regions/$file.csv.gz" | cmp - "$work/$file-counts.csv"
done
sh "$build" "$MAKOTO_SEED" "$work/timing" timing
"$work/timing" 21 > "$work/overhead.csv"
cut -d, -f1-6 "$work/overhead.csv" > "$work/timed-cases.csv"
gzip -dc regions/overhead.csv.gz | cut -d, -f1-6 | cmp - "$work/timed-cases.csv"
if [ "$offline" = 1 ]; then exit 0; fi

./landscapes.sh --previous "$work/landscapes-previous.csv" \
    --current "$work/landscapes-current.csv" --prefixes "$work/prefixes.csv" \
    --summary "$work/summary.csv" --losses "$work/losses.csv"
gzip -dc regions/prefixes.csv.gz | cmp - "$work/prefixes.csv"

./paired.sh --previous "$previous" --out "$work/small.csv" \
    --dimensions 3 5 10 --instances 111 112 113 114 115
for instances in "111 112 113 114 115" "11 12 13 14 15"
do
    # shellcheck disable=SC2086
    ./paired.sh --previous "$previous" --out "$work/large-${instances%% *}.csv" \
        --dimensions 20 40 80 160 --instances $instances
done
awk 'NR == 1 || FNR > 1' "$work/small.csv" "$work/large-111.csv" "$work/large-11.csv" > "$work/coco.csv"
./overhead.sh --previous "$previous" --check-inputs --movable 288

# Alternate which version goes first in each round.
printf 'round,version,set,family,space,axes,instance,calls,ns\n' > "$work/searches.csv"
for round in 1 2 3 4 5 6 7
do
    order="previous current"
    if [ $((round % 2)) = 0 ]; then order="current previous"; fi
    for version in $order
    do
        "$work/$version" --landscapes --times |
            sed -e 1d -e "s/^/$round,$version,/" >> "$work/searches.csv"
    done
done
./regions.sh --ranges "$work/ranges-current.csv" --coco "$work/coco.csv" \
    --searches "$work/searches.csv" --overhead "$work/overhead.csv"
