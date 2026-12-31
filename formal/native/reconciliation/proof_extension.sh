#!/usr/bin/env bash
# Source after reservation_host.sh. The caller supplies a private work
# directory, validated paths and the worker bound. Each layer waits until
# lean, leanchecker and the exact dependency report agree for every import.
set -euo pipefail

proof_init() {
    PROOF_SERIES=${PROOF_SERIES:-$(build_reader proof_series)}
    plan=$here/proof_series/modules.json
}

proof_compile() {
    local stage=$1 out=$2 src=$3 layers=$4 ordinary=${5-}
    local name pid failed
    local -a pids wave
    S1_PACKAGE=${S1_PACKAGE:-$(build_reader s1_package)}
    "$S1_PACKAGE" incremental "$src" "$out" >"$layers"
    while read -r -a wave; do
        pids=()
        for name in "${wave[@]}"; do
            (
                export LEAN_PATH=$out PATH=$lean_bin:$PATH
                echo "Checking $name"
                cd "$out"
                # Only the original deferred batch uses Lean's default options.
                if [[ $ordinary ]] && grep -Fxq "$name" "$ordinary"; then
                    set --
                else
                    set -- -DautoImplicit=false -DwarningAsError=true
                fi
                {
                    "$lean_bin/lean" -j1 -s65536 "$@" \
                        -o "$name.olean" "$name.lean"
                    "$lean_bin/leanchecker" "$name"
                } >"$name.log" 2>&1
                "$PROOF_SERIES" log "$stage" "$plan" "$out" "$name" >/dev/null
                echo "Passed $name"
            ) </dev/null &
            pids+=("$!")
            if (( ${#pids[@]} == jobs )) || [[ $name == "${wave[${#wave[@]}-1]}" ]]; then
                failed=0
                for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
                if (( failed )); then return 1; fi
                pids=()
            fi
        done
    done <"$layers"
}
