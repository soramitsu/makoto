#!/bin/bash
# Run in a Python environment with ../requirements.txt installed.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

run_pair() {
    local name="$1"
    shift
    ./paired.sh --previous twins --current ninth --out "$work/$name.csv" "$@"
}

for pilot in early threshold
do
    ./paired.sh --previous twins --current "ninth-$pilot" --out "$work/$pilot.csv" \
        --workers 1 --budget 4096 --dimensions 640 --functions 16 --instances 2347
done
# Select using the broader condition, before checking the new peak test.
./screen_corner.sh --previous twins --workers 6 --out "$work/screen.csv"
ids=$(./screen_corner.sh --selected "$work/screen.csv")
./paired.sh --previous twins --current ninth-broad --out "$work/broad.csv" \
    --workers 4 --scaled --dimensions 640 --functions 16 --instances $ids
run_pair follow --workers 4 --scaled --dimensions 640 --functions 16 --instances $ids
run_pair independent --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 20001 20100)

./benchmark.sh --policy ninth --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy ninth --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy ninth --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair focus --workers 1 --repeats 16 --dimensions 320 640 --functions 16 --instances 11 12 13 14 15
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1200)
run_pair weier-b --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1201 2400)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2401 2450)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2451 2500)
run_pair extension320 --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair extension --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2347
run_pair other --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2301 2310)
run_pair other-new --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2401 2410)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 2347
for suffix in "" "-repeat"
do
    sh target_time.sh --study ninth --pairs 32 --previous twins --current ninth --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2401 2450)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2401 2450)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2451 2500)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2451 2500)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous twins --current ninth --short-batches --out "$work/overhead$suffix.csv"
done

for suffix in "" "-repeat" "-3"
do
    ./overhead.sh --previous twins --current ninth --short-batches --vary-dimensions --out "$work/vary$suffix.csv"
    ./overhead.sh --previous twins --current ninth --short-batches --collide-dimensions --out "$work/cold$suffix.csv"
    ./overhead.sh --previous twins --current ninth --short-batches --evict-dimensions --out "$work/pressure$suffix.csv"
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2401 2500)
./overhead.sh --previous twins --check-inputs
./study.sh ninth "$work" --replay twins
