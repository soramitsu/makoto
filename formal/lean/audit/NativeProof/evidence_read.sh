#!/usr/bin/env bash
# Compare serde with the independent Lean typed certificate reader.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--ofuda FILE ...] [--lean-path DIR]"; }
invalid() { usage >&2; exit 2; }
archives=()
lean_path="$root/formal/lean/.lake/build/lib/lean"
while (( $# )); do
    case $1 in
        --ofuda) [[ $# -ge 2 && -f $2 ]] || invalid
            archives+=("$(realpath "$2")"); shift 2 ;;
        --lean-path) [[ $# -ge 2 && -d $2 ]] || invalid
            lean_path=$(cd "$2" && pwd -P); shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/evidence-read.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/evidence_decoder/tools.sh"
inspect_source
generate_payloads
"$EVIDENCE_SCHEMA" coverage "$root" "$here/evidence_schema" > "$work/coverage"
"$EVIDENCE_DECODER" reader "$root" "$here" "$work/schema" > "$work/reader.rs"
compile_observer "$work/reader.rs" "$work/reader"
cases="$here/evidence_decoder/reader.json"
mkdir "$work/cases"
"$EVIDENCE_DECODER" samples "$work/cases" "$work/direct" "$work/services" \
    "$cases" "$work/coverage" > "$work/fixtures"
cp "$work/fixtures" "$work/paths"
if (( ${#archives[@]} )); then
    for i in "${!archives[@]}"; do
        file=${archives[i]}
        name=${file##*/}
        stem=${name%.*}
        mkdir "$work/archive$i"
        "$EVIDENCE_DECODER" snapshot "$work/archive$i" "${file%/*}/${stem:-$name}.evidence" \
            "$file" "$work/coverage" >> "$work/paths"
    done
fi
"$EVIDENCE_DECODER" index "$work/paths" > "$work/files.json"
cp "$here/evidence_decoder/Reader.lean.in" "$work/Reader.lean"
lean=$(cd "$here/../.." && lake env which lean)
"$work/reader" "$work/files.json" > "$work/rust"
(cd "$work" && LEAN_PATH="$lean_path${LEAN_PATH:+:$LEAN_PATH}" "$lean" -DwarningAsError=true \
    --run Reader.lean files.json) > "$work/lean"
"$EVIDENCE_DECODER" compare "$work/fixtures" "$work/files.json" "$work/rust" "$work/lean" "$cases"
