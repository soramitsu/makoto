#!/bin/sh
# Judge the earlier programs and the generated ones, and run those that the
# validator accepts. Five changes of the validator accept too much.
set -eu
root=$1 assets=$2 observers=$3 bin=$4 work=$5
own=$root/formal/native/raw_runs/observe
mkdir "$work/changed" "$work/scratch" "$work/earlier" "$work/generated"
"$observers/runs" full "$own/full.txt" "$work/earlier"
"$observers/runs" static "$own/static.txt" "$work/generated"
while read -r label cases; do
    output=$work/scratch/$label
    selected=$work/changed/$label
    mkdir "$output" "$selected"
    if [ "$label" = SpelledPaths ]; then
        "$observers/changed" --change "$label" static "$own/static.txt" "$output" </dev/null
    else
        "$observers/changed" --change "$label" static "$own/static.txt" "$output" named </dev/null
    fi
    "$bin" "$output" select "$work/generated" "$selected" "$cases"
    echo "Ran changed validator $label"
done <"$assets/static.runs"
name=case_join_agree.accepted
prefix=$work/generated/$name
for label in Answer Steps LostDrop; do
    dest=$work/changed/$label
    mkdir "$dest"
    if [ "$label" = LostDrop ]; then
        cp "$prefix.seen" "$dest/"
        "$bin" "$prefix.json" altered "$prefix.seen" "$label" >"$dest/$name.json"
    else
        cp "$prefix.json" "$dest/"
        "$bin" "$prefix.json" altered "$prefix.seen" "$label" >"$dest/$name.seen"
    fi
done
