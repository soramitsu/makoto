#!/usr/bin/env bash
# Execute one observer invocation and keep the C only for mismatches.
set -euo pipefail
checker=$1 driver=$2 work=$3 stage=$4 cases=$5 mutations=$6 seed=$7
id=$8 kind=$9 value=${10}
args=()
if [[ $kind == plant ]]; then
    "$checker" plant "$value" >"$stage/$id.plant"
    {
        IFS= read -r -d '' program
        IFS= read -r -d '' before
        IFS= read -r -d '' after
    } <"$stage/$id.plant"
    name=control-$value
    file=$work/programs/$program.mkt
    args=(--plant "$before" "$after")
    cases=$((5 * cases))
else
    file=$value
    name=${file##*/}
    name=${name%.*}
    [[ -n $name && $name != . && $name != .. ]] || exit 2
    args=(--mutations "$mutations")
fi
dir=$stage/run-$id
if ! "$driver" --work "$dir" --cases "$cases" --seed "$seed" "${args[@]}" "$file" \
        >"$stage/$id.lines" 2>"$stage/$id.stderr"; then
    "$checker" failed "$name" "$stage/$id.stderr"
    exit 1
fi
code=0
if [[ $kind == plant ]]; then
    "$checker" observed "$stage/$id.lines" "$value" >"$stage/results/$id.planted" || code=$?
else
    "$checker" observed "$stage/$id.lines" || code=$?
    mv "$stage/$id.lines" "$stage/results/$id.normal"
fi
if ((code > 1)); then exit "$code"; fi
if [[ -e $work/runs/$name || -L $work/runs/$name ]]; then mv "$work/runs/$name" "$stage/old-$id"; fi
if ((code == 1)); then mv "$dir" "$work/runs/$name"; else rm -rf "$dir"; fi
