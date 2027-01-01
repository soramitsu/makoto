#!/bin/sh
# Run the observer on the programs of the control and data records.
set -eu
kind=$1 root=$2 observers=$3 bin=$4 work=$5
own=$root/formal/native/raw_runs/observe
if [ "$kind" = data ]; then
    mkdir "$work/previous" "$work/actual"
    # The interpreter as it was before its repair, and as it is.
    "$observers/changed" --change KeptField data "$own/programs.txt" "$work/previous"
    "$observers/runs" data "$own/programs.txt" "$work/actual"
fi
mkdir "$work/observed"
"$observers/runs" control "$root/toolchain/validate/cases/samples.txt" "$own/programs.txt" "$work/observed"
"$bin" "$work/observed" materialize >/dev/null
