#!/usr/bin/env bash
# Keep the Rust observer outputs together. Makoto checks their identity,
# projects the entry and display, and checks the table replay separately.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --history DIR [--traces | --module DemoExecution|DemoTable]" >&2
    exit 2
}
[[ $# -ge 2 && $# -le 4 && $1 == --history && -d $2 ]] || usage
history=$(cd "$2" && pwd -P)
mode=traces
if [[ $# == 3 ]]; then
    [[ $3 == --traces ]] || usage
elif [[ $# == 4 ]]; then
    [[ $3 == --module && ( $4 == DemoExecution || $4 == DemoTable ) ]] || usage
    mode=$4
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/demo-projection.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build_tool() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/../$name/Kamotsu.toml" "$here/../$name/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${DEMO_PROJECTION:-} ]]; then
    build_tool demo_projection
    DEMO_PROJECTION="$work/demo_projection/target/debug/demo_projection"
fi
cp "$history/"{core.json,process.c,traces.json} "$work/"
inputs=("$work/core.json" "$work/process.c" "$work/traces.json" "$here/comparison.json")
case $mode in
    traces) "$DEMO_PROJECTION" traces "${inputs[@]}" ;;
    DemoExecution) "$DEMO_PROJECTION" "$mode" "${inputs[@]}" "$here/../DemoExecution.lean.inc" ;;
    DemoTable)
        if [[ -z ${TABLE_REPLAY:-} ]]; then
            build_tool table_replay
            TABLE_REPLAY="$work/table_replay/target/debug/table_replay"
        fi
        "$DEMO_PROJECTION" display "${inputs[@]}" > "$work/display"
        "$DEMO_PROJECTION" stateful "${inputs[@]}" > "$work/stateful"
        "$TABLE_REPLAY" demo "$work/traces.json" "$work/display" "$work/stateful" "$here/../DemoTable.lean.inc" ;;
esac
