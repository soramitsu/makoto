#!/usr/bin/env bash
# Sourced by the ownership and mixed proof drivers. Reuse only checked
# parents, then replay each layer and capture the actual Lean transcript.
replay() {
    local group=$1 key=$2
    local step=$logs/$key-log
    mkdir "$step"
    "$S1_PACKAGE" incremental "$group" "$tree" >"$step/layers"
    if [[ $key == parents ]] && (( ${#checked[@]} )); then
        for i in "${!checked[@]}"; do checked[$i]=$(cd "${checked[$i]}" && pwd -P); done
        bash "$pkg/reuse.sh" "$tree" "$step/layers" "${checked[@]}"
        echo 'Trusting earlier objects with matching regenerated sources.'
    else
        sh "$pkg/replay.sh" "$tree" "$step" "$jobs" --modules-only
        "$S1_PACKAGE" transcript "$group" "$tree" "$step" >"$logs/$key"
    fi
}
execute() (
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    if [[ $1 == --run ]]; then ulimit -s "$(ulimit -H -s)"; fi
    lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" 2>&1
)
