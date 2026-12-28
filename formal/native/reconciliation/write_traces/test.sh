#!/bin/sh
# Compare every name and declaration against the original generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker=$work/target/debug/write_traces
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
for mode in project paths selectors; do
    jq -acn --slurpfile terms "$here/terms.jsonl" --arg mode "$mode" \
        -f "$here/fixture.jq" >"$mode"
done
cp project contracts
jq -acs . "$here/terms.jsonl" >terms
jq -ac 'map([.,([..|arrays|select(.[0]=="field")]|unique)])' terms >symbolic
while read -r mode expected; do
    if [ "$mode" = writes ]; then
        jq -ac '[(.[:274] | map(.[0])),[["final",1,[[1,0],[1,1]]],["final",2,[[3,0],[3,1],[2,2]]],["fp16"]]]' project.out >writes
    fi
    "$checker" "$mode" "$mode" >"$mode.out"
    if [ "$(shasum -a 256 "$mode.out" | cut -d' ' -f1)" != "$expected" ]; then
        echo "different $mode output" >&2
        exit 1
    fi
done < "$here/reference.sha256"
reject() {
    if "$checker" "$1" changed >out 2>error || [ -s out ]; then
        echo "accepted invalid $1" >&2
        exit 1
    fi
    grep -qx 'invalid conditional write or selector table' error
}
while read -r input; do
    printf '%s\n' "$input" >changed
    reject project
done < "$here/rejected.jsonl"
while read -r mode edit; do
    jq -ac "$edit" "$mode" >changed
    reject "$mode"
done <<'EDITS'
writes .[1][0][0]="changed"
writes .[0][0][2][1]=["reply","x",["num",0],["num",0],["num",0],["num",0],["num",0],["num",0]]
paths .[0][0][0][1][0]="unknown"
selectors .[1:]
selectors .[0][0]="SVL"
selectors .[-1]=.[0]
EDITS
echo "Matched 3,386 histories, 274 traces, 3,909 decoder paths and 1,769 selectors. Rejected 13 mutations."
if [ "${WRITE_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH=$work LEAN_NUM_THREADS=1
    tail -n +2 writes.out >ExecutionWritesRows.lean
    tail -n +2 selectors.out >InnerLengthRows.lean
    tail -n +2 paths.out >PathRows.lean
    for name in ExecutionOperands ExecutionWrites ExecutionWritesRows ScalarValues ScalarWords ScalarScan \
                InnerLengths InnerLengthRows InnerPaths PathRows; do
        if [ ! -f "$name.lean" ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" >"$name.log" || {
            cat "$name.log" >&2
            exit 1
        }
        if grep -E 'sorryAx|ofReduceBool' "$name.log"; then exit 1; fi
        leanchecker "$name"
    done
    test "$(cat ./*.log | wc -l | tr -d ' ')" = 118
    echo "Checked 118 declarations across ten Lean modules"
fi
