#!/usr/bin/env bash
# Regenerate the reader's signed clauses and instruction observations.
set -euo pipefail
[[ $# = 3 ]] || exit 2
native=$(cd "$(dirname "$0")/../.." && pwd -P)
inputs=$1/inputs
image=$2
work=$3
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/release/frame_checks/binding.sh
. "$release/frame_checks/binding.sh"
reader=$MAKOTO_IMAGE_READER
checker=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
project() { sh "$release/term_projection/linked.sh" "$image" "$core" "$1"; }
project open-result >"$work/result"
head -n 1 "$work/result" >"$work/native"
sed '1d' "$work/result" >"$work/FrameOpenObserved"
project crc-reader >"$work/registers"
head -n 1 "$work/registers" >"$work/call"
sed '1d' "$work/registers" >"$work/OpenRegisters"
project open-calls >"$work/FrameOpenCalls"
project header-observed >"$work/header"
sed '1d' "$work/header" >"$work/HeaderObserved"
"$signed" header-readers "$core" >"$work/HeaderContracts"
id=$("$checker" open-entry "$core")
"$signed" open-reader "$core" "$id" >"$work/openPost"

# Compare the complete text section with the ordered function ranges.
"$reader" index "$image" >"$work/index"
"$reader" linkage "$image" >"$work/linkage"
jq -ce '[.sections[.text][2:4]]' "$work/index" >"$work/section"
jq -ce '[.functions[]|[.[0],.[2]]]' "$work/index" >"$work/functions"
"$reader" text "$image" "$work/section" >"$work/all"
"$reader" text "$image" "$work/functions" >"$work/code"
cmp "$work/all" "$work/code" >&2
jq -ceS --slurpfile ranges "$work/functions" '
    {starts:($ranges[0]|map(.[0])|sort), imports:(.imports|map(.[0])|sort), probes:(.probes|sort),
     stops:(.imports|map(select(.[1]=="_exit" or .[1]=="___stack_chk_fail")|.[0])|sort)}' \
    "$work/linkage" >"$work/environment"
"$audit" transitive "$work/environment" "$work/code" >"$work/declarations"

printf '["_mk_crc64_xz_copy"]' >"$work/key"
"$reader" code "$image" "$work/key" >"$work/body"
jq -ce '[[.[0][0],(.[0][1]|length)/2]]' "$work/body" >"$work/helper-range"
"$reader" text "$image" "$work/helper-range" >"$work/helper"
project open-stack >"$work/stack"
project reader-controls >"$work/caller-edits"
project comparison-controls >"$work/result-edits"
jq -ceS --slurpfile ids "$work/ids" --slurpfile signed "$work/signed" \
    --slurpfile paths "$work/native" --slurpfile helper "$work/helper-range" --slurpfile call "$work/call" \
    --slurpfile stack "$work/stack" --slurpfile caller "$work/caller-edits" --slurpfile result "$work/result-edits" '
    {identity:$ids[0],signed:$signed[0],native:$paths[0],helper:$helper[0][0][0],call:$call[0],
     headers:(.entries|with_entries(.key|=sub("^frame::";"")|.value=[.value.base,.value.code])),
     stack_bytes:$stack[0],mutation_controls:{caller:$caller[0],result:$result[0]}}' \
    "$work/selection" >"$work/observations"
