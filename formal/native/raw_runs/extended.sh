#!/bin/sh
# Run the interpreter and six changes of it on the value operations.
set -eu
root=$1 assets=$2 observers=$3 bin=$4 work=$5
programs=$root/formal/native/raw_runs/observe/full.txt
mkdir "$work/actual" "$work/changed"
"$observers/runs" full "$programs" "$work/actual"
while read -r label cases; do
    selected=$work/changed/$label
    mkdir "$selected"
    "$observers/changed" --change "$label" full "$programs" "$selected" "$cases" </dev/null
    for program in $cases; do
        case "$program" in
            int_*) count=$("$bin" "$selected/$program.json" differences "$selected/$program.runs")
                  [ "$count" -gt 0 ] || { echo "The scalar checker accepted $label" >&2; exit 1; };;
        esac
    done
    echo "Ran changed interpreter $label"
done <"$assets/full.runs"
mkdir "$work/changed/SwappedArms"
"$bin" "$work/actual/option_take.json" swap >"$work/changed/SwappedArms/option_take.json"
cp "$work/actual/option_take.runs" "$work/changed/SwappedArms/"
