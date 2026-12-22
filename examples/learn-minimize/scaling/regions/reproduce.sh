#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Sources and measurements in %s\n' "$work"
crate="$work/tree/crates/makoto-learn"
mkdir -p "$work/tree/crates" "$work/timing"
cp -R ../../../crates/makoto-learn "$crate"
cp -R "$crate/src" "$work/current"
cp -R "$crate/src" "$work/previous"
patch -d "$work/previous" -F0 -p1 < regions/previous.patch
rm "$work/previous/minimize/regions.rs"

# Compile the benchmark program once against each solver.
for version in previous current
do
    mkdir "$work/$version-bin"
    printf '#[path = "%s/minimize.rs"] pub mod minimize;\n' "$work/$version" > "$work/$version-bin/lib.rs"
    rustc --edition=2021 -O --crate-name makoto_learn --crate-type rlib \
        "$work/$version-bin/lib.rs" -o "$work/$version-bin/libmakoto_learn.rlib"
    rustc --edition=2021 -O --extern makoto_learn="$work/$version-bin/libmakoto_learn.rlib" \
        "$crate/examples/minimize.rs" -o "$work/$version-bin/minimize"
    "$work/$version-bin/minimize" --landscapes > "$work/landscapes-$version.csv"
    "$work/$version-bin/minimize" --ranges > "$work/ranges-$version.csv"
done
gzip -dc ranges/trials.csv.gz | cmp - "$work/ranges-previous.csv"
gzip -dc regions/ranges.csv.gz | cmp - "$work/ranges-current.csv"
python3 -S landscapes.py --previous "$work/landscapes-previous.csv" \
    --current "$work/landscapes-current.csv" --prefixes "$work/prefixes.csv" \
    --summary "$work/summary.csv" --losses "$work/losses.csv"
for file in landscapes-previous landscapes
do
    run="$work/$file.csv"
    if [ "$file" = landscapes ]; then run="$work/landscapes-current.csv"; fi
    gzip -dc "regions/$file.csv.gz" | cmp - <(cut -d, -f1-12 "$run")
done
gzip -dc regions/prefixes.csv.gz | cmp - "$work/prefixes.csv"

python paired.py --previous "$work/previous" --out "$work/small.csv" \
    --dimensions 3 5 10 --instances 111 112 113 114 115
for instances in "111 112 113 114 115" "11 12 13 14 15"
do
    # shellcheck disable=SC2086
    python paired.py --previous "$work/previous" --out "$work/large-${instances%% *}.csv" \
        --dimensions 20 40 80 160 --instances $instances
done
awk 'NR == 1 || FNR > 1' "$work/small.csv" "$work/large-111.csv" "$work/large-11.csv" > "$work/coco.csv"
python overhead.py --previous "$work/previous" --check-inputs --movable 288

# Alternate which version goes first in each round.
printf 'round,version,set,family,space,axes,instance,calls,ns\n' > "$work/searches.csv"
for round in 1 2 3 4 5 6 7
do
    order="previous current"
    if [ $((round % 2)) = 0 ]; then order="current previous"; fi
    for version in $order
    do
        "$work/$version-bin/minimize" --landscapes --times |
            sed -e 1d -e "s/^/$round,$version,/" >> "$work/searches.csv"
    done
done
cp regions/timing.rs "$work/timing/"
for version in previous current
do
    mkdir -p "$work/timing/$version/minimize"
    cp "$work/$version/minimize.rs" "$work/timing/$version/"
    cp "$work/$version"/minimize/*.rs "$work/timing/$version/minimize/"
done
rustc --edition=2021 -O "$work/timing/timing.rs" -o "$work/timing/timing"
"$work/timing/timing" 21 > "$work/overhead.csv"
python3 -S regions.py --ranges "$work/ranges-current.csv" --coco "$work/coco.csv" \
    --searches "$work/searches.csv" --overhead "$work/overhead.csv"
