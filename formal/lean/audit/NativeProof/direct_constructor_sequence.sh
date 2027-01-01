#!/usr/bin/env bash
# Compare raw sequence reads, whole premise equalities and direct graph atoms.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 [--inventory FILE --graphs FILE] [--mutations]"
    echo 'Always check the sequence rules of toolchain/nativeproof. With both files, also run the Lean comparison.'
}
mode=plain
inventory=''
graphs=''
while (( $# )); do
    case "$1" in
        --mutations) mode=controls ;;
        --inventory|--graphs)
            [[ $# -ge 2 && -n $2 ]] || { usage >&2; exit 2; }
            if [[ $1 == --inventory ]]; then inventory=$2; else graphs=$2; fi
            shift ;;
        --inventory=*) inventory=${1#*=} ;;
        --graphs=*) graphs=${1#*=} ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done

if [[ $mode == controls ]]; then
    bash "$here/lowering.sh" direct_sequence --source-controls
else
    bash "$here/lowering.sh" direct_sequence
fi
if [[ -z $inventory && -z $graphs ]]; then exit 0; fi
if [[ -z $inventory || -z $graphs ]]; then
    echo 'supply both --inventory and --graphs' >&2
    exit 2
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sequence-syntax.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${DIRECT_SEQUENCE:-} ]]; then
    cp -R "$here/direct_constructor_sequence"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    DIRECT_SEQUENCE=$work/target/debug/direct_sequence
fi
"$DIRECT_SEQUENCE" "$mode" "$inventory" "$graphs" "$work/cases.jsonl" "$work/changed.jsonl" > "$work/report"
cp "$here/direct_constructor_sequence.lean.in" "$work/DirectSequenceComparison.lean"
cd "$here/../.."
observe() {
    lean -DwarningAsError=true --run "$work/DirectSequenceComparison.lean" "$1"
}
observe "$work/cases.jsonl"
if [[ $mode == controls ]]; then
    if observe "$work/changed.jsonl" > "$work/out" 2> "$work/error" || ! grep -q 'result mismatch' "$work/error"; then
        echo 'changed observation was not rejected by the comparison' >&2
        exit 1
    fi
fi
cat "$work/report"
