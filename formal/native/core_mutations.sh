#!/bin/bash
# Exercise linked, Core and proof-level rejections. core_controls plans
# each change and accepts only the expected refusal.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: core_verify.sh --mutations --core CORE --object IMAGE [--proof-only]'; }
bad() { printf 'core_verify.sh --mutations: %s\n' "$1" >&2; usage >&2; exit 2; }
native=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
core='' image='' proof_only=
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --proof-only) proof_only=yes; shift ;;
        --core=*) core=${1#*=}; shift ;;
        --object=*) image=${1#*=}; shift ;;
        --core|--object)
            [ "$#" -ge 2 ] || bad "argument $1: expected one argument"
            if [ "$1" = --core ]; then core=$2; else image=$2; fi
            shift 2 ;;
        *) bad "unrecognized argument: $1" ;;
    esac
done
if [ -z "$core" ] || [ -z "$image" ]; then bad 'the following arguments are required: --core, --object'; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/core-mutations.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
cp -- "$core" "$work/core"
cp -- "$image" "$work/image"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
MAKOTO_CORE_EQUIVALENCE=${MAKOTO_CORE_EQUIVALENCE:-$(literal_build core_equivalence)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_OBSERVER MAKOTO_CORE_EQUIVALENCE MAKOTO_RUP_CHECK
control=${MAKOTO_CORE_CONTROLS:-$(literal_build core_controls)}
copies=${MAKOTO_COPY_LOOP:-$(literal_build copy_loop)}
# step FILE COMMAND...: a checker that prints nothing has failed, whatever
# its status. Its empty file could pass for a refused control.
step() {
    local file=$1
    shift
    "$@" >"$file" || return $?
    [ -s "$file" ] || { echo 'empty checker result' >&2; return 1; }
}
step "$work/plan" "$control" plan

# verdict KIND LABEL STATUS LOG [PUBLISHED]
verdict() {
    jq -cn --arg kind "$1" --arg label "$2" --argjson status "$3" --argjson published "${5:-false}" \
        '{$kind,$label,$status,$published}' >"$work/observation"
    step "$work/outcome" "$control" verdict "$work/observation" "$4" || {
        echo "invalid Core control or unexpected verification outcome for $2:" >&2
        cat "$4" >&2
        exit 1
    }
    cat "$work/outcome"
}
# observe KIND LABEL OUT ARG...: the verifier has to refuse these inputs.
observe() {
    local kind=$1 label=$2 out=$3 status=0 published=false
    shift 3
    bash "$native/core_verify.sh" "$@" --output "$out" >"$work/log" 2>&1 || status=$?
    if [ -e "$out/core-results.json" ]; then published=true; fi
    verdict "$kind" "$label" "$status" "$work/log" "$published"
}
# refused KIND LABEL COMMAND...: the checker has to refuse this evidence.
refused() {
    local kind=$1 label=$2 status=0
    shift 2
    "$@" >"$work/log" 2>&1 || status=$?
    case $status in
        0|1) ;;
        *) echo "$1 ended with status $status" >&2; exit 1 ;;
    esac
    verdict "$kind" "$label" "$status" "$work/log"
}

if [ -z "$proof_only" ]; then
    controls=${MAKOTO_IMAGE_CONTROLS:-$(literal_build image_controls)}
    step "$work/ranges" "$MAKOTO_IMAGE_READER" ranges "$work/image" "$work/core"
    jq -cS --slurpfile ranges "$work/ranges" '{fns:(.fns|map(.name)),entries:$ranges[0]}' "$work/core" >"$work/metadata"
    size=$(wc -c <"$work/image")
    index=0
    last=false
    while [ "$last" != true ]; do
        step "$work/change" "$controls" core "$work/metadata" "$work/image" "$index"
        head -n 1 "$work/change" >"$work/header"
        tail -n +2 "$work/change" >"$work/mutant.dylib"
        [ "$(wc -c <"$work/mutant.dylib")" -eq "$size" ] || { echo 'invalid control image length' >&2; exit 1; }
        cp "$work/core" "$work/core.json"
        strict=$(jq -r .strict "$work/header")
        label=$(jq -er .label "$work/header")
        name=$(jq -er .name "$work/header")
        if [ "$strict" = true ]; then step "$work/core.json" "$control" strict "$work/core"; fi
        observe image "$label" "$work/results" --core "$work/core.json" --object "$work/mutant.dylib" --only "$name"
        last=$(jq -r .last "$work/header")
        index=$((index+1))
    done
fi

step "$work/changed" "$control" destination "$work/core"
label=$(jq -er .copy "$work/plan")
refused copy "$label" "$copies" "$work/changed"
name=$(jq -er .entry "$work/plan")
set -- --core "$work/core" --object "$work/image" --only "$name"
report=$work/archive/core-results.json
bash "$native/core_verify.sh" "$@" --output "$work/archive" >/dev/null
bash "$native/core_verify.sh" "$@" --replay "$report" --output "$work/replayed" >/dev/null
step "$work/altered" "$control" archive "$report"
retained=$work/archive/$(head -n 1 "$work/altered")
rm -f "$retained.gz"
: >"$retained"
refused rup-empty 'empty refutation in independent replay' \
    "$MAKOTO_RUP_CHECK" "${retained%/*}/problem.cnf" "$retained"
jq -r '.replay[]|@tsv' "$work/plan" >"$work/replays"
while IFS='	' read -r kind label; do
    if [ "$kind" = identity ]; then tail -n +2 "$work/altered" >"$report"; fi
    observe "$kind" "$label" "$work/invalid-replay" "$@" --replay "$report"
done <"$work/replays"
jq -j .cnf "$work/plan" >"$work/problem.cnf"
jq -j .proof "$work/plan" >"$work/proof.lrat"
"$MAKOTO_RUP_CHECK" "$work/problem.cnf" "$work/proof.lrat" >/dev/null
count=$(jq '.invalid|length' "$work/plan")
for ((i=0; i<count; i++)); do
    jq -j --argjson i "$i" '.invalid[$i][1]' "$work/plan" >"$work/proof.lrat"
    label=$(jq -er --argjson i "$i" '.invalid[$i][0]' "$work/plan")
    refused rup "$label" "$MAKOTO_RUP_CHECK" "$work/problem.cnf" "$work/proof.lrat"
done
finished=yes
