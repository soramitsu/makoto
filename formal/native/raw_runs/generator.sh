#!/bin/sh
# Write the packages of the goal record with the obligations that
# toolchain/obligations gives for them. Each changed generator runs only on
# the directed cases.
set -eu
root=$1 assets=$2 observers=$3 bin=$4 work=$5
cases=$root/formal/lean/audit/S1/observers/programs.txt
mkdir "$work/scratch" "$work/changed" "$work/generated"
"$observers/programs" "$work/generated" "$cases"
while read -r label names; do
    test -n "$names"
    output=$work/scratch/$label
    selected=$work/changed/$label
    mkdir "$output" "$selected"
    "$observers/changed" "$output" "$cases" directed "$label" </dev/null
    "$bin" "$output" changed-goals "$work/generated" "$selected"
    echo "Ran changed generator $label"
done <"$assets/goals.runs"
