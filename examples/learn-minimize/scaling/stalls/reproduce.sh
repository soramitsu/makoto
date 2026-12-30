#!/bin/bash
# Run from a Python environment with ../requirements.txt installed.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
printf 'Trials and frozen source in %s\n' "$work"
src="$work/current/crates/makoto-learn/src"
runner="$work/current/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$src/minimize" "$runner"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -p1 < ridge6/previous.patch
patch -d "$src" -p1 < bend8/previous.patch
patch -d "$src" -p1 < trough7/previous.patch
patch -d "$src" -p1 < horizon5/previous.patch
patch -d "$src" -p1 < range14/previous.patch
patch -d "$src" -p1 < reconsider/previous.patch
patch -d "$src" -p1 < crossing/previous.patch
patch -d "$src" -p1 < fourlate/previous.patch
patch -d "$src" -p1 < ninth/previous.patch
patch -d "$src" -p1 < twins/previous.patch
patch -d "$src" -p1 < sweep/previous.patch
patch -d "$src" -p1 < rescue/previous.patch
patch -d "$src" -p1 < rebound/previous.patch
patch -d "$src" -p1 < recall/previous.patch
patch -d "$src" -p1 < turns/previous.patch
patch -d "$src" -p1 < plateau/previous.patch
cp -R "$src" "$old"
patch -d "$old" -p1 < stalls/previous.patch

# Run the final replay against the same restored optimizer as the timed runs.
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R stalls continuation "$runner/"
cd "$runner"

run_pair() {
    local name="$1"
    shift
    "$runner/paired.sh" --previous "$old" --out "$work/$name.csv" "$@"
}

"$runner/benchmark.sh" --workers 4 --out "$work/fixed.csv"
"$runner/benchmark.sh" --workers 4 --scaled --out "$work/scaled.csv"
"$runner/benchmark.sh" --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 600)
run_pair weier-b --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 601 1200)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1201 1250)
run_pair extra --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1251 1300)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1101 1129
run_pair short-two --workers 1 --repeats 96 --budget 128 --dimensions 640 --functions 16 --instances 1101 1129
run_pair extension --workers 1 --budget 4096 --dimensions 320 --functions 16 --instances 1297
for suffix in "" "-repeat"
do
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1201 1250)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1201 1250)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1251 1300)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1251 1300)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    "$runner/overhead.sh" --previous continuation --current stalls --short-batches --out "$work/overhead$suffix.csv"
done

# COCO limits the length of an explicit instance selection. Split the
# two lists into small blocks and keep just the first CSV header.
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -p1 < stalls/broad.patch
runner="$work/broad/examples/learn-minimize/scaling"
cat stalls/early.txt stalls/late.txt | xargs -n 32 > "$work/blocks"
i=0
while read -r ids
do
    i=$((i + 1))
    run_pair "broad-$i" --workers 3 --scaled --dimensions 640 --functions 16 --instances $ids
    if [ "$i" = 1 ]; then
        head -1 "$work/broad-$i.csv" > "$work/broad.csv"
    fi
    tail -n +2 "$work/broad-$i.csv" >> "$work/broad.csv"
done < "$work/blocks"

./study.sh stalls "$work" --replay "$old"
