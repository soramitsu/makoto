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
cp -R "$src" "$old"
patch -d "$old" -p1 < plateau/previous.patch

# Run the final replay against the same restored optimizer as the timed runs.
cp *.py *.rs "$runner/"
cp -R plateau stalls "$runner/"
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python "$runner/paired.py" --previous "$old" --out "$work/$name.csv" "$@"
}

python "$runner/benchmark.py" --workers 4 --out "$work/fixed.csv"
python "$runner/benchmark.py" --workers 4 --scaled --out "$work/scaled.csv"
python "$runner/benchmark.py" --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 650)
run_pair weier-b --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 651 1300)
run_pair fresh --workers 3 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1301 1350)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1351 1400)
run_pair replay320 --workers 1 --repeats 24 --dimensions 320 --functions 16 --instances 1297
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1202 1203 1209
python target_time.py --study plateau --previous "$old" --current "$src" --out "$work/target.csv"
run_pair extension --workers 1 --budget 4096 --dimensions 320 --functions 16 --instances 1297
for suffix in "" "-repeat"
do
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1301 1350)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1301 1350)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1351 1400)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1351 1400)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    python "$runner/overhead.py" --previous "$old" --short-batches --out "$work/overhead$suffix.csv"
done

# Repeat the two broader switches in a separate build.
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -p1 < plateau/broad.patch
runner="$work/broad/examples/learn-minimize/scaling"
for d in 320 640
do
    run_pair "pilot$d" --workers 2 --scaled --dimensions "$d" --functions 16 --instances $(cat "plateau/pilot$d.txt")
done

python plateau.py "$work" --replay "$old"
