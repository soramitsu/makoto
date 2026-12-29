#!/usr/bin/env bash
# Run the controls, or print one Lean body for the linked proof driver.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --core FILE [--updates | --history | --edits | --module NAME]" >&2
    exit 2
}
[[ $# -ge 2 && $# -le 4 && $1 == --core && -f $2 ]] || usage
core=$2
mode=controls
if [[ $# == 3 ]]; then
    case $3 in
        --updates) mode=updates ;;
        --history) mode=history ;;
        --edits) mode=edits ;;
        *) usage ;;
    esac
elif [[ $# == 4 ]]; then
    [[ $3 == --module ]] || usage
    case $4 in
        AppendCore|SelectedCore|MutationCore|FreshCore|CloneCore|ByteLoop|EditHelpers|RestoreCore|UndoCore|EditCore|GetAllocation|SearchExecution) mode=$4 ;;
        *) usage ;;
    esac
fi
if [[ -z ${TABLE_PROJECTION:-} ]]; then
    work=$(mktemp -d "${TMPDIR:-/tmp}/table-projection.XXXXXXXX")
    trap 'rm -r "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    TABLE_PROJECTION="$work/target/debug/table_projection"
fi
table=("$here/functions.json" "$here/model.json.in")
history=("$here/history_functions.json" "$here/history_model.json.in")
case $mode in
    updates) inputs=("${table[@]}" "$here/updates_controls.json") ;;
    history) inputs=("${history[@]}" "$here/history_controls.json") ;;
    edits) inputs=("${history[@]}") ;;
    RestoreCore|UndoCore|EditCore) inputs=("${history[@]}" "$here/../$mode.lean.inc") ;;
    GetAllocation|SearchExecution)
        inputs=("$here/read_functions.json" "$here/read_model.json.in" "$here/read_edits.json" "$here/../$mode.lean.inc") ;;
    FreshCore) inputs=("${table[@]}" "${history[@]}" "$here/../FreshCore.lean.inc" "$here/fresh_edits.json") ;;
    CloneCore|ByteLoop|EditHelpers)
        inputs=("${history[@]}" "$here/history_edits.json" "$here/../$mode.lean.inc") ;;
    controls) inputs=("${table[@]}" "$here/edits.json") ;;
    *) inputs=("${table[@]}" "$here/edits.json" "$here/../$mode.lean.inc") ;;
esac
"$TABLE_PROJECTION" "$mode" "$core" "${inputs[@]}"
