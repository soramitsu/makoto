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
cp -R "$src" "$old"
patch -d "$old" -p1 < fourlate/previous.patch

# Keep the historical data and the target timing bridge beside the audit.
cp *.py *.rs "$runner/"
cp -R ninth "$runner/"
mkdir "$runner/fourlate"
cp fourlate/broad.patch fourlate/early.patch fourlate/cache.patch "$runner/fourlate/"
mkdir "$runner/plateau"
cp plateau/target.rs "$runner/plateau/"
cd "$runner"

run_pair() {
    local name="$1"
    shift
    python paired.py --previous "$old" --out "$work/$name.csv" "$@"
}

for pilot in early broad
do
    cp -R "$work/current" "$work/$pilot"
    patch -d "$work/$pilot/crates/makoto-learn/src" -p1 < "fourlate/$pilot.patch"
    instances=(2457)
    if [ "$pilot" = broad ]; then
        instances=(23 204 468 1312 1379 1696 2383 2454 2459)
    fi
    (cd "$work/$pilot/examples/learn-minimize/scaling" &&
        run_pair "$pilot" --workers 3 --scaled --dimensions 640 --functions 16 --instances "${instances[@]}")
done

# Include every match from the preceding 10,000-instance screen.
ids=$(python -S -c 'import screen_corner
from pathlib import Path
print(*screen_corner.selected(Path("ninth/screen.csv.gz")))')
run_pair follow --workers 3 --scaled --dimensions 640 --functions 16 --instances $ids
run_pair independent --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 20001 20100)

python benchmark.py --workers 4 --out "$work/fixed.csv"
python benchmark.py --workers 5 --scaled --out "$work/scaled.csv"
python benchmark.py --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair multimodal --workers 4 --repeats 4 --dimensions 320 640 --functions $(seq 15 24) --instances 11 12 13 14 15
run_pair focus --workers 1 --repeats 16 --dimensions 320 640 --functions 16 --instances 11 12 13 14 15
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1250)
run_pair weier-b --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1251 2500)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2501 2550)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2551 2600)
run_pair extension320 --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair previous --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2347
run_pair extension --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2409 2454 2457 2459
run_pair other --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2401 2410)
run_pair other-new --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2501 2510)
run_pair replay640 --workers 1 --repeats 16 --dimensions 640 --functions 16 --instances 2409 2454 2457 2459
for suffix in "" "-repeat"
do
    python target_time.py --study fourlate --pairs 16 --previous "$old" --current "$src" --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2501 2550)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2501 2550)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2551 2600)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2551 2600)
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
    done
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2501 2600)

# Repeat the ten-size test and isolate the search and lookup changes.
for variant in search table cache
do
    cp -R "$work/current" "$work/$variant"
    variant_src="$work/$variant/crates/makoto-learn/src"
    case "$variant" in
        search) cp "$old/minimize.rs" "$variant_src/" ;;
        table) cp "$old/minimize/block.rs" "$variant_src/minimize/" ;;
        cache) patch -d "$variant_src" -p1 < fourlate/cache.patch ;;
    esac
done
for trial in 1 2 3
do
    for variant in current search table cache
    do
        (cd "$work/$variant/examples/learn-minimize/scaling" &&
            python overhead.py --previous "$old" --short-batches --evict-dimensions \
                --out "$work/stress-$variant-$trial.csv")
    done
done
python overhead.py --previous "$old" --check-inputs
python fourlate.py "$work" --replay "$old"
