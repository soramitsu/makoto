#!/usr/bin/env bash
# Stage the pinned program and caller, then replay all hook and log controls.
set -euo pipefail
usage="Usage: $0 [--guard | --lookup | --caller | --predicates | --scopes | --assignments | --branches] --history DIR [--observe] [--write FILE | --check FILE]"
variant=
if [[ $# == 1 && ( $1 == --help || $1 == -h ) ]]; then
    echo "$usage"
    exit 0
fi
if [[ $# -gt 0 && ( $1 == --assignments || $1 == --branches ) ]]; then
    here=$(cd "$(dirname "$0")" && pwd -P)
    exec python3 -B "$here/local_guard_capture.py" "$@"
fi
if [[ $# -gt 0 && ( $1 == --guard || $1 == --lookup || $1 == --predicates || $1 == --caller || $1 == --scopes ) ]]; then
    variant=${1#--}
    shift
fi
if [[ $# != 2 || $1 != --history ]]; then echo "$usage" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/local-probes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=$here/local_probes
if [[ -z ${LOCAL_PROBES:-} ]]; then
    cp -R "$src/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    LOCAL_PROBES=$work/target/debug/local_probes
fi
if [[ -n $variant && $variant != scopes ]]; then
    if [[ ( $variant == guard || $variant == lookup ) && -z ${BRANCH_VARIANTS:-} ]]; then
        mkdir "$work/variants"
        cp -R "$here/branch_variants/"{Kamotsu.toml,src} "$work/variants/"
        "${KAMOTSU:-kamotsu}" --package "$work/variants" build >&2
        BRANCH_VARIANTS=$work/variants/target/debug/branch_variants
    fi
    export LOCAL_PROBES BRANCH_VARIANTS
    python3 -B "$here/local_guard_capture.py" --history "$2" --variants "$variant"
    exit 0
fi
python3 -B "$here/arena_capture.py" --history "$2" --stage-local "$work/c"
if [[ $variant == scopes ]]; then
    if [[ -z ${DESCRIPTOR_SCOPES:-} ]]; then
        mkdir "$work/scopes"
        cp -R "$here/descriptor_scopes/"{Kamotsu.toml,src} "$work/scopes/"
        "${KAMOTSU:-kamotsu}" --package "$work/scopes" build >&2
        DESCRIPTOR_SCOPES=$work/scopes/target/debug/descriptor_scopes
    fi
    "$LOCAL_PROBES" process "$src/sites.tsv" "$work/c/process.c" > "$work/process.c"
    "$LOCAL_PROBES" caller "$src/sites.tsv" "$work/c/table_cases.c" > "$work/table_cases.c"
    "$DESCRIPTOR_SCOPES" controls "$work/process.c" "$work/table_cases.c"
    exit 0
fi
"$LOCAL_PROBES" controls "$src/sites.tsv" "$work/c/process.c" "$work/c/table_cases.c" \
    "$src/samples.txt" "$src/expected.json"
