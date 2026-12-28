#!/bin/sh
# Compare the independent observer's 48 original rows to their walk and
# composition results, including the exact source of every theorem.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/field_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

compose() {
    "$bin" compose "$here/observations.json" payload "$1" "$2" "$3" "$here/writer.lean.inc"
}

reject() {
    if compose "$1" "$2" "$3" > out 2> error || [ -s out ]; then
        echo "Unexpected acceptance of $1 $2 $3" >&2
        exit 1
    fi
    grep -qx "$4" error
}

xxd -r -p "$here/payload.hex" > payload
xxd -r -p "$here/wrapper.hex" > wrapper
test "$(digest payload)" = a4613fa1351e51a6b3bb25cc366e4e19fe766d58ad9ce23840dd88a61152d4cc
test "$(digest wrapper)" = 8265920752735fcd341efe1aec74d7cd04b4ca2ad745ea4adf343853cb53bece
"$bin" progress "$here/observations.json" payload "$here/walk.lean.inc" > progress
test "$(digest progress)" = 32aeea76601b446397398ad3446dcf931eaaa0369aae46d430ae8f9defe353e4
jq -jr '.[0]' progress > FieldProgress.lean
jq '.[1]' progress > receipt
compose receipt FieldProgress.lean wrapper > composed
test "$(digest composed)" = e6294fc44de25576ad064ce8dec8d70005b5f9b4739473a194dc0c9bea5d6cab
jq -jr '.[0]' composed > FieldTotal.lean
jq -jr '.[1]' composed > FieldWriter.lean

jq '.image_sha256="wrong"' receipt > changed
reject changed FieldProgress.lean wrapper 'field-progress.json checked a different linked candidate'
jq '.entries["payload::finish_field"].pc += 4' receipt > changed
reject changed FieldProgress.lean wrapper 'unbound field backpatch proof'
reject receipt FieldTotal.lean wrapper 'unbound field backpatch proof'
sed '24s/^97100094$/98100094/' "$here/wrapper.hex" | xxd -r -p > edited
reject receipt FieldProgress.lean edited 'changed field handoff'
sed '24s/^97100094$/00000000/' "$here/wrapper.hex" | xxd -r -p > edited
reject receipt FieldProgress.lean edited 'changed field handoff'
sed '$d' "$here/wrapper.hex" | xxd -r -p > edited
reject receipt FieldProgress.lean edited 'changed field handoff'
jq -r '.entries["payload::finish_field"].instruction_counts | keys[]' receipt > cases
test "$(wc -l < cases)" -eq 48
while IFS= read -r name; do
    jq --arg name "$name" '.entries["payload::finish_field"].instruction_counts[$name] += 1' receipt > changed
    reject changed FieldProgress.lean wrapper 'field instruction count changed'
done < cases
echo 'Matched 48 cases and 23 paths, rejected 48 changed costs, three dependency changes and three wrapper edits'

if [ "${FIELD_CHECK_LEAN:-0}" = 1 ]; then
    cp "$here/../../Flow.lean" Flow.lean
    cp "$here/../ControlBounds.lean.inc" ControlBounds.lean
    { echo 'import ControlBounds'; cat "$here/../acyclic_progress.lean.inc"; } > Acyclic.lean
    export LEAN_PATH=.
    for name in Flow ControlBounds FieldProgress FieldTotal Acyclic FieldWriter; do
        lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
fi
