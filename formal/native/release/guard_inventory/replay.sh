#!/usr/bin/env bash
# Bind protected entry proofs or run the manifest's refusal controls with
# the same native readers. All input and proof directories are snapshots
# prepared by composition_index.sh or composition_mutations.sh.
set -euo pipefail
native=$(cd -- "$(dirname "$0")/../.." && pwd -P)
mode=${1-}
case $mode in
    index) [[ $# = 3 ]]; work=$2 base=$3 ;;
    controls) [[ $# = 4 ]]; work=$4 base=$4 ;;
    *) echo 'expected index WORK BASE or controls IMAGE CORE JOBS' >&2; exit 2 ;;
esac
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
guard=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
export MAKOTO_GUARD_INVENTORY=$guard
pkg=$release/guard_inventory
locations() {
    local key raw path
    for key in body reload flow normal typed linked bounds; do
        raw=$(jq -er --arg key "$key" 'if $key=="bounds" then .bounds.file else .protected_guards[$key].file end' "$work/refs")
        if [[ $raw != /* ]]; then raw=$base/$raw; fi
        path=$(realpath "$raw")
        dirname "$path" >"$work/from-$key"
    done
    jq -cen --rawfile body "$work/from-body" --rawfile reload "$work/from-reload" \
        --rawfile flow "$work/from-flow" --rawfile normal "$work/from-normal" \
        --rawfile typed "$work/from-typed" --rawfile linked "$work/from-linked" \
        --slurpfile refs "$work/refs" '
        {body:$body,reload:$reload,flow:$flow,normal:$normal,typed:$typed,linked:$linked}
        | map_values(rtrimstr("\n")) + {normal_sha:$refs[0].protected_guards.normal.sha256}' >"$work/paths"
    "$guard" transfers "$work/metadata" "$work/checked" "$work/image" >"$work/transfers"
}
packet() {
    "$guard" guard-packet "$work/metadata" "$work/transfers" "$work/image" \
        "$work/checked" "$work/checks" "$1" "$work/paths"
}
theorem() {
    "$guard" protected "$1" "$pkg/GuardFailureCalls.lean.inc" "$pkg/GuardFailure.json.in"
}
compile() {
    local dir=$1 name=$2 deps
    deps=$dir:$(cat "$work/from-linked"):$(cat "$work/from-flow"):$(cat "$work/from-reload")
    deps=$deps:$(cat "$work/from-bounds"):$formal/.lake/build/lib/lean
    sh "$release/guard_observer/compile.sh" "$dir/$name.lean" "$dir" "$deps"
}
if [[ $mode = index ]]; then
    locations
    out=$work/ready/protected-guards
    mkdir -p "$out"
    packet "$work/guard-reports" >"$work/before"
    theorem "$work/before" >"$work/theorem"
    jq -ejr '.[0]' "$work/theorem" >"$out/GuardFailureCalls.lean"
    compile "$out" GuardFailureCalls >&2
    packet "$work/guard-reports" >"$work/after"
    cmp "$work/before" "$work/after"
    jq -aeS '.[1]' "$work/theorem" >"$out/failure-sites.json"
    "$guard" guard-receipt "$work/guard-reports" "$out/GuardFailureCalls.lean" "$out/failure-sites.json"
    exit 0
fi

reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
export MAKOTO_IMAGE_READER=$reader MAKOTO_STRING_EVIDENCE=$suite
MAKOTO_REVISION=${MAKOTO_REVISION:-$(literal_build release/revision)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
export MAKOTO_REVISION MAKOTO_CORE_TABLES
cp "$2" "$work/image"
cp "$3" "$work/core"
cp "$work/manifest" "$work/refs"
cp "$work/original" "$work/checks"
"$suite" canonical "$work/core" >"$work/checked"
"$reader" index "$work/image" >"$work/index"
"$reader" entries "$work/image" "$work/core" >"$work/entries"
"$reader" linkage "$work/image" >"$work/linkage"
"$guard" metadata "$work/index" "$work/image" "$work/entries" "$work/linkage" >"$work/metadata"
observe() {
    local label=$1 error
    shift
    if "$@" >"$work/output" 2>"$work/errors"; then
        jq -cn --arg k "$label" '{($k):null}'
    else
        case "$label" in
            site*) error=$(head -n 1 "$work/errors") ;;
            wrong) cat "$work/output" "$work/errors" | jq -Rsc --arg k "$label" '{($k):.}'; return ;;
            *) error=$(cat "$work/errors") ;;
        esac
        jq -cn --arg k "$label" --arg error "$error" '{($k):$error}'
    fi >>"$work/changes"
}
collect() { "$guard" collect "$work/metadata" "$work/checked" "$work/image" "$1"; }
replay() { bash "$release/composition_index.sh" "$work/image" "$1" "$2" "$work/checked-index"; }
: >"$work/changes"
observe original collect "$work/original"
shopt -s nullglob
for file in "$work"/site[0-9]; do observe "${file##*/}" collect "$file"; done
for file in "$work"/index[0-9]; do observe "${file##*/}" replay "$work/core" "$file"; done
observe index3 replay "$work/other-core.json" "$work/manifest"
observe index4 replay "$work/other-contract.json" "$work/manifest"
if jq -e 'has("protected_guards")' "$work/refs" >/dev/null; then
    locations
    for file in "$work"/guard[0-9]; do
        packet "$file" >"$work/candidate"
        observe "${file##*/}" theorem "$work/candidate"
    done
    cp "$work/wrong.lean" "$work/WrongGuardFailureWord.lean"
    observe wrong compile "$work" WrongGuardFailureWord
fi
jq -aeSs 'add' "$work/changes" >"$work/observations"
