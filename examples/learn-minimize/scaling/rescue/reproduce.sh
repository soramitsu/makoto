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
cp -R "$src" "$old"
patch -d "$old" -p1 < rescue/previous.patch

# Keep the historical data and the target timing bridge beside the audit.
cp *.py *.rs "$runner/"
cp -R rebound "$runner/"
mkdir "$runner/plateau"
cp plateau/target.rs "$runner/plateau/"
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -p1 < rescue/broad.patch
cp -R "$work/current" "$work/cluster"
patch -d "$work/cluster/crates/makoto-learn/src" -p1 < rescue/cluster.patch
cp -R "$work/current" "$work/stride"
patch -d "$work/stride/crates/makoto-learn/src" -p1 < rescue/stride.patch
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python paired.py --previous "$old" --out "$work/$name.csv" "$@"
}

(cd "$work/broad/examples/learn-minimize/scaling" &&
    run_pair pilot320 --workers 3 --scaled --dimensions 320 --functions 16 --instances 910 1277 1297 1333 1768 1822 1845 1880 &&
    run_pair pilot640 --workers 3 --scaled --dimensions 640 --functions 16 --instances 230 242 1830 1849 1850 1858)
(cd "$work/stride/examples/learn-minimize/scaling" &&
    run_pair stride --workers 2 --scaled --dimensions 640 --functions 16 --instances 230 1858 1906)
(cd "$work/cluster/examples/learn-minimize/scaling" &&
    run_pair cluster --workers 2 --scaled --dimensions 320 --functions 16 --instances 1822 1845 2013)
python benchmark.py --workers 4 --out "$work/fixed.csv"
python benchmark.py --workers 5 --scaled --out "$work/scaled.csv"
python benchmark.py --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 950)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 951 1900)
run_pair review --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1901 2100)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2101 2150)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2151 2200)
run_pair extension --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1822 1845
run_pair pending320 --workers 2 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair pending640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair replay320 --workers 1 --repeats 24 --dimensions 320 --functions 16 --instances 1822 1845
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1830 1849 1850 1858
for suffix in "" "-repeat"
do
    python target_time.py --study rescue --previous "$old" --current "$src" --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2101 2150)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2101 2150)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2151 2200)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2151 2200)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    python overhead.py --previous "$old" --short-batches --out "$work/overhead$suffix.csv"
done

for suffix in "" "-repeat" "-3"
do
    python overhead.py --previous "$old" --short-batches --vary-dimensions --out "$work/vary$suffix.csv"
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2101 2200)
python rescue.py "$work" --replay "$old"
