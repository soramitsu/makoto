#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Sources and measurements in %s\n' "$work"
src="$work/current/crates/makoto-learn/src"
runner="$work/current/examples/learn-minimize/scaling"
old="$work/previous"
prior="$work/horizon5"
mkdir -p "$src/minimize" "$runner/plateau" "$runner/bend8"
cp bend8/isolate.rs "$runner/bend8/"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < bend8/previous.patch
cp -R "$old" "$prior"
patch -d "$prior" -F0 -p1 < trough7/previous.patch
# Keep the new decisions with the original probe loop.
cp -R "$src" "$work/policy"
patch -d "$work/policy" -F0 -p1 < bend8/policy.patch
cp *.py *.rs "$runner/"
cp -R crossing reconsider range14 horizon5 trough7 "$runner/"
cp plateau/target.rs "$runner/plateau/"
# Disable midpoint reuse but keep the new rules and by-value capture.
eight="$work/eight/crates/makoto-learn/src"
mkdir -p "$eight" "$work/eight/examples/learn-minimize/scaling"
cp -R "$src/" "$eight/"
patch -d "$eight" -F0 -p1 < bend8/eight.patch
cp *.py *.rs "$work/eight/examples/learn-minimize/scaling/"
# Reproduce the four-coordinate trial with and without one codegen unit.
cp -R "$work/eight" "$work/four"
cp "$src/minimize/block.rs" "$work/four/crates/makoto-learn/src/minimize/"
patch -d "$work/four/crates/makoto-learn/src" -F0 -p1 < bend8/four.patch
# Change only the mask capture on the old solver.
loop="$work/loop/crates/makoto-learn/src"
mkdir -p "$loop" "$work/loop/examples/learn-minimize/scaling"
cp -R "$old/" "$loop/"
patch -d "$loop" -F0 -p1 < bend8/move.patch
cp *.py *.rs "$work/loop/examples/learn-minimize/scaling/"
cd "$runner"
python reconsider_paths.py --study bend8 --previous "$old" --out "$work/paths.csv"
python reconsider_trials.py --study bend8 --previous "$old" --out "$work" --workers 7
python target_time.py --study bend8 --pairs 24 --previous "$old" --out "$work/target.csv"
python overhead.py --previous "$old" --check-inputs
python bend8_isolate.py --prior "$prior" --previous "$old" --out "$work/isolated.csv"
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                policy-overhead move-overhead eight-overhead four-overhead four-single
    do
        extra=""
        count=2
        source=$old
        program=overhead.py
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) source=$prior; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            eight-overhead) program="$work/eight/examples/learn-minimize/scaling/overhead.py"; count=3 ;;
            four-overhead) program="$work/four/examples/learn-minimize/scaling/overhead.py"; count=3 ;;
            four-single) program="$work/four/examples/learn-minimize/scaling/overhead.py"; extra="--single-unit" ;;
            move-overhead) program="$work/loop/examples/learn-minimize/scaling/overhead.py" ;;
            policy-overhead) source="$work/policy" ;;
        esac
        for i in $(seq 1 "$count")
        do
            python "$program" --previous "$source" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
python bend8.py "$work" --replay "$old"
