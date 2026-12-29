#!/usr/bin/env bash
# The measured caller is data. Only the independently pinned interpreter
# compiled from the trusted local checkout is ever run.
source "$(dirname "$0")/receipt_probe.sh"

seed_execute() {
    local n
    probe_compile seed
    "$work/seed" <"$work/binary" >"$work/trace"
    "$SEED_WORDS" trace "$work/trace" >"$work/report"
    dd if="$work/trace" of="$work/sample" bs=10752 count=1 2>/dev/null
    "$SEED_WORDS" sample "$work/sample" >/dev/null
    for ((n=0;n<17;n++)); do
        "$SEED_WORDS" edit "$work/binary" "$n" >"$work/changed"
        if "$work/seed" --sample <"$work/changed" >"$work/out" 2>"$work/log"; then
            "$SEED_WORDS" mismatch "$work/binary" "$n" "$work/out" "$work/sample" >/dev/null
        else
            "$SEED_WORDS" diagnostic "$work/binary" "$n" "$work/log" "$work/sample" >/dev/null
        fi
    done
}

measured_probe seed "$@"
