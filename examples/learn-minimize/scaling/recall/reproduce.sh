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
cp -R "$src" "$old"
patch -d "$old" -p1 < recall/previous.patch

# Keep the historical data and the target timing bridge beside the audit.
cp *.py *.rs "$runner/"
cp -R turns "$runner/"
mkdir "$runner/plateau"
cp plateau/target.rs "$runner/plateau/"
mkdir "$runner/recall"
cp recall/pilot.txt "$runner/recall/"
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -p1 < recall/broad.patch
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python paired.py --previous "$old" --out "$work/$name.csv" "$@"
}

(cd "$work/broad/examples/learn-minimize/scaling" &&
    run_pair pilot --workers 3 --scaled --dimensions 640 --functions 16 --instances $(cat recall/pilot.txt))
python benchmark.py --workers 4 --out "$work/fixed.csv"
python benchmark.py --workers 5 --scaled --out "$work/scaled.csv"
python benchmark.py --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 850)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 851 1700)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1701 1750)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1751 1800)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1425 1505 1631 1633 1669 1682 1695 1696
for suffix in "" "-repeat"
do
    python target_time.py --study recall --previous "$old" --current "$src" --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1701 1750)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1701 1750)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1751 1800)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1751 1800)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    python overhead.py --previous "$old" --short-batches --out "$work/overhead$suffix.csv"
done

python recall.py "$work" --replay "$old"
