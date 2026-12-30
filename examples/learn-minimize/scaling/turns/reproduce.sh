#!/bin/bash
# Run in a Python environment with ../requirements.txt installed.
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
cp -R "$src" "$old"
patch -d "$old" -p1 < turns/previous.patch

# Use the same restored sources for paired trials and the final replay.
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R plateau "$runner/plateau"
mkdir "$runner/turns"
cp turns/pilot.txt "$runner/turns/"
for version in broad first delayed
do
    cp -R "$work/current" "$work/$version"
    patch -d "$work/$version/crates/makoto-learn/src" -p1 < "turns/$version.patch"
done
cd "$runner"

run_pair() {
    local name="$1"
    shift
    ./paired.sh --previous "$old" --out "$work/$name.csv" "$@"
}

(cd "$work/broad/examples/learn-minimize/scaling" &&
    run_pair pilot --workers 2 --scaled --dimensions 640 --functions 16 --instances $(cat turns/pilot.txt))
(cd "$work/first/examples/learn-minimize/scaling" &&
    run_pair first --workers 1 --scaled --dimensions 640 --functions 16 --instances 1446 1493)
(cd "$work/delayed/examples/learn-minimize/scaling" &&
    run_pair delayed --workers 1 --scaled --dimensions 640 --functions 16 --instances 1535)
./benchmark.sh --workers 4 --out "$work/fixed.csv"
./benchmark.sh --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 700)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 701 1400)
run_pair review --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1401 1600)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1601 1650)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1651 1700)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1312 1370 1372 1379 1398
for suffix in "" "-repeat"
do
    sh target_time.sh --study turns --previous plateau --current turns --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1601 1650)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1601 1650)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1651 1700)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1651 1700)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous plateau --current turns --short-batches --out "$work/overhead$suffix.csv"
done

./study.sh turns "$work" --replay "$old"
