#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
history=$(cd "$1" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/report-test.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cd "$work"
for tool in local_origins lookup_index evaluation_index assignment_cases payload_trace observer_stream \
            descriptor_paths descriptor_samples local_probes guard_trace; do
    key=$(printf '%s' "$tool" | tr '[:lower:]' '[:upper:]')
    if [[ -z ${!key:-} ]]; then
        mkdir "$tool"
        cp -R "$here/../$tool/"{Kamotsu.toml,src} "$tool/"
        "${KAMOTSU:-kamotsu}" --package "$work/$tool" build
        export "$key=$work/$tool/target/debug/$tool"
    fi
done
for mode in local lookup evaluation; do
    run=(bash "$here/../local_reports.sh" --history "$history")
    if [[ $mode != local ]]; then run+=("--$mode"); fi
    "${run[@]}" --write "$mode"
    "${run[@]}" --check "$mode"
    cp "$mode"/*.tsv .
done
shasum -a 256 -c "$here/indexes.sha256"
printf 'changed\n' >> evaluation/timeline.tsv
cp evaluation/timeline.tsv saved
for option in --check --write; do
    if "${run[@]}" "$option" evaluation; then exit 1; fi
    cmp saved evaluation/timeline.tsv
done
echo "Matched all eight reports and preserved the changed table"
