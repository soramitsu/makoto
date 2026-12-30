#!/usr/bin/env bash
# Reconstruct both LLVM listings and Lean sources without running a
# compiler, loading a proof object or executing any archived binary.
set -euo pipefail
# shellcheck source=selector_sources.sh
source "$(dirname "$0")/selector_sources.sh"
[[ $# == 2 && ( $1 == room || $1 == grouped ) && -d $2 ]] || exit 2
mode=$1
archive=$(cd "$2" && pwd -P)
selector_init
out=$work/generated
retained=$work/retained
mkdir "$out" "$work/room" "$work/grouped"
printf '%s' "$mode" >"$work/mode"
private_copy "$archive/$mode-proof" "$retained"
selection_suite "$mode" "$archive/tools"
"$checks" select-snapshot "$here" "$out" "$work" >"$work/order"
"$llvm" entry-axioms room "$retained/RoomEntry.log" >"$work/RoomEntry.checked"
if [[ $mode == grouped ]]; then
    while IFS= read -r name; do
        if [[ $name == GroupedEntry ]]; then
            "$llvm" entry-axioms grouped "$retained/$name.log"
        else
            printf '%s' "$name" >"$work/label"
            "$schedule" grouped "$here/lean_schedule/dependencies.json" "$work/label" "$retained/$name.log"
        fi >"$work/$name.checked"
    done <"$work/grouped/names"
fi
"$checks" select-retained "$here" "$retained" "$work"
