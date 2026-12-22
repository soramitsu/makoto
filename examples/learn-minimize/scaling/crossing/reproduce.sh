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
cp -R "$src" "$old"
patch -d "$old" -p1 < crossing/previous.patch

# Keep the historical data and the target timing bridge beside the audit.
cp *.py *.rs "$runner/"
cp -R fourlate ninth "$runner/"
mkdir "$runner/crossing"
cp crossing/*.patch "$runner/crossing/"
mkdir "$runner/plateau"
cp plateau/target.rs "$runner/plateau/"
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python paired.py --previous "$old" --out "$work/$name.csv" "$@"
}

# Different sign cycles can tie at the first target yet diverge afterwards.
for pilot in long loose initial
do
    cp -R "$work/current" "$work/$pilot"
    patch -d "$work/$pilot/crates/makoto-learn/src" -p1 < "crossing/$pilot.patch"
done
(cd "$work/long/examples/learn-minimize/scaling" &&
    run_pair long --workers 1 --budget 4096 --dimensions 640 --functions 16 --instances 2527)
(cd "$work/loose/examples/learn-minimize/scaling" &&
    run_pair loose --workers 2 --scaled --dimensions 640 --functions 16 --instances 472 572 2554)

# Include every match from the preceding 10,000-instance screen.
ids=$(python -S -c 'import screen_corner
from pathlib import Path
print(*screen_corner.selected(Path("ninth/screen.csv.gz")))')
run_pair follow --workers 3 --scaled --dimensions 640 --functions 16 --instances $ids
run_pair independent --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 20001 20100)

run_pair unseen --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 20101 20200)

python benchmark.py --workers 4 --out "$work/fixed.csv"
python benchmark.py --workers 4 --scaled --out "$work/scaled.csv"
python benchmark.py --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair multimodal --workers 4 --repeats 4 --dimensions 320 640 --functions $(seq 15 24) --instances 11 12 13 14 15
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 11 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1300)
run_pair weier-b --workers 11 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1301 2600)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2601 2650)
run_pair extra --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2651 2700)
run_pair extension320 --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair previous --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2409 2454 2457 2459
run_pair prior --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2347
run_pair extension --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2506 2527 2550 2554
run_pair other --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2501 2510)
run_pair other-new --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2601 2610)
run_pair replay640 --workers 1 --repeats 16 --dimensions 640 --functions 16 --instances 2506 2527 2550 2554
for suffix in "" "-repeat"
do
    python target_time.py --study crossing --pairs 16 --previous "$old" --current "$src" --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2601 2650)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2601 2650)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2651 2700)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2651 2700)
run_pair unseen320 --workers 1 --budget 4096 --dimensions 320 --functions 16 --instances 20107 20187
run_pair unseen640 --workers 1 --budget 4096 --dimensions 640 --functions 16 --instances 20112
run_pair held --workers 1 --budget 4096 --dimensions 640 --functions 16 --instances 2622 2631

for layout in "" "-swap"
do
    flag=""
    if [ -n "$layout" ]; then
        flag=--reverse-layout
    fi
    for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
    do
        python overhead.py --previous "$old" --short-batches $flag --out "$work/overhead$layout$suffix.csv"
    done
    for suffix in "" "-repeat" "-3"
    do
        python overhead.py --previous "$old" --short-batches $flag --vary-dimensions --out "$work/vary$layout$suffix.csv"
        python overhead.py --previous "$old" --short-batches $flag --collide-dimensions --out "$work/cold$layout$suffix.csv"
        python overhead.py --previous "$old" --short-batches $flag --evict-dimensions --out "$work/pressure$layout$suffix.csv"
        python overhead.py --previous "$old" --short-batches $flag --overflow-dimensions --out "$work/overflow$layout$suffix.csv"
        (cd "$work/initial/examples/learn-minimize/scaling" &&
            python overhead.py --previous "$old" --short-batches $flag --evict-dimensions --out "$work/initial-pressure$layout$suffix.csv")
    done
done
python overhead.py --previous "$old" --check-inputs
python crossing.py "$work" --replay "$old"
