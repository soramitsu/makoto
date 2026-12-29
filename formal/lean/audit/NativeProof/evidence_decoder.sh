#!/usr/bin/env bash
# Inspect the production schema and either run rustc on the actual
# dispatcher or compare the independent Lean encoder with its fixtures.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write] [--schema-only] [--wire] [--lean-path DIR]"; }
invalid() { usage >&2; exit 2; }
write=0
schema_only=0
wire=0
lean_path=
while (( $# )); do
    case "$1" in
        --write) write=1; shift ;;
        --schema-only) schema_only=1; shift ;;
        --wire) wire=1; shift ;;
        --lean-path) [[ $# -ge 2 && -d $2 ]] || invalid
            lean_path=$(cd "$2" && pwd -P); shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/evidence-decoder.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/evidence_decoder/tools.sh"
inspect_source
if (( write )); then
    cp "$work/EvidenceSource.lean" "$here/EvidenceSource.lean"
else
    cmp "$here/EvidenceSource.lean" "$work/EvidenceSource.lean"
fi
if (( wire )); then
    generate_payloads
    "$EVIDENCE_DECODER" wire "$work" "$work/direct" "$work/services" > "$work/summary"
    run=(lake env)
    if [[ -n $lean_path ]]; then
        run+=(env "LEAN_PATH=$lean_path${LEAN_PATH:+:$LEAN_PATH}")
    fi
    run+=(lean -DwarningAsError=true)
    (cd "$here/../.." && "${run[@]}" --run "$work/wire.lean") > "$work/actual"
    cmp "$work/wire.expected" "$work/actual"
    (cd "$here/../.." && "${run[@]}" "$work/reduce.lean")
    cat "$work/summary"
elif (( ! schema_only )); then
    generate_payloads
    "$EVIDENCE_DECODER" harness "$root" "$here" "$work/schema" > "$work/main.rs"
    compile_observer "$work/main.rs" "$work/audit"
    mutations="$here/evidence_decoder/mutations.json"
    mkdir "$work/cases"
    "$EVIDENCE_DECODER" plan "$work/cases" "$work/direct" "$work/services" "$mutations" > "$work/plan"
    index=0
    while IFS=' ' read -r -a labels; do
        "$work/audit" "$work/cases" "$index" "${labels[@]}" > "$work/actual$index"
        index=$((index + 1))
    done < "$work/plan"
    "$EVIDENCE_DECODER" report "$work" "$work/direct" "$work/services" "$mutations" "$work/schema"
fi
