#!/bin/bash
# Run in a Python environment with ../requirements.txt installed.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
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
cp -R "$src" "$old"
patch -d "$old" -p1 < sweep/previous.patch

# Keep the historical data and the target timing bridge beside the audit.
cp *.py *.rs "$runner/"
cp -R rescue "$runner/"
mkdir "$runner/plateau"
cp plateau/target.rs "$runner/plateau/"
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -p1 < sweep/broad.patch
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python paired.py --previous "$old" --out "$work/$name.csv" "$@"
}

(cd "$work/broad/examples/learn-minimize/scaling" &&
    run_pair pilot320 --workers 2 --scaled --dimensions 320 --functions 16 --instances 225 846 913 1018 1049 1332 1424 1502 1506 1734 1858 1913 1916 1939 1976 2000 2068 2176 &&
    run_pair pilot640 --workers 2 --scaled --dimensions 640 --functions 16 --instances 843 1930 2111 2126 &&
    run_pair linear --workers 1 --scaled --dimensions 640 --functions 5 --instances 5 12)
run_pair linear-control --workers 1 --scaled --dimensions 640 --functions 5 --instances 5 12
python benchmark.py --workers 4 --out "$work/fixed.csv"
python benchmark.py --workers 5 --scaled --out "$work/scaled.csv"
python benchmark.py --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1100)
run_pair weier-b --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1101 2200)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2201 2250)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2251 2300)
run_pair extension320 --workers 2 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair replay320 --workers 1 --repeats 24 --dimensions 320 --functions 16 --instances 1916 2000 2068
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1901 1907 1930 1942 1943 1969 2080 2096 2111 2126 2187
for suffix in "" "-repeat"
do
    python target_time.py --study sweep --previous "$old" --current "$src" --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2201 2250)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2201 2250)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2251 2300)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2251 2300)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    python overhead.py --previous "$old" --short-batches --out "$work/overhead$suffix.csv"
done

for suffix in "" "-repeat" "-3"
do
    python overhead.py --previous "$old" --short-batches --vary-dimensions --out "$work/vary$suffix.csv"
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2201 2300)
python target_time.py --study sweep --previous "$old" --current "$src" --instance 1969 --pairs 64 --out "$work/target-check.csv"
python sweep.py "$work" --replay "$old"
