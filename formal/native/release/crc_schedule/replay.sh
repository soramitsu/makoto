#!/usr/bin/env bash
# Connect the independent linked-word projections and import reader to
# the native CRC schedule and prepared encoder checkers.
set -euo pipefail
export LC_ALL=C
phase=${1-}
shift
case $phase in
    schedule) count=3 usage='crc_read_schedule.sh IMAGE FRAME OUT' ;;
    lane_tail) count=4 usage='crc_read_lane_tail.sh IMAGE FRAME SCHEDULE OUT' ;;
    wide) count=4 usage='crc_read_wide.sh IMAGE FRAME LANE OUT' ;;
    entry) count=5 usage='crc_read_entry.sh IMAGE FRAME SCHEDULE LANE OUT' ;;
    suffix) count=5 usage='crc_read_suffix.sh IMAGE FRAME LANE ENTRY OUT' ;;
    caller) count=4 usage='prepared_crc_call.sh INPUTS PREPARED FRAME OUT' ;;
    machine) count=10 usage='prepared_crc_machine.sh INPUTS PREPARED ASSIGNMENT CALLER ENTRY LANE WIDE SUFFIX FRAME OUT [--loadable-image FILE]' ;;
    *) exit 2 ;;
esac
invalid() { echo "usage: $usage" >&2; exit 2; }
loadable=
args=()
while (( $# )); do
    case $1 in
        -h|--help) echo "usage: $usage"; exit 0 ;;
        --loadable-image)
            [[ $phase = machine && $# -ge 2 && -n $2 && $2 != -* ]] || invalid
            loadable=$2
            shift ;;
        --loadable-image=?*)
            [[ $phase = machine ]] || invalid
            loadable=${1#*=} ;;
        ''|-*) invalid ;;
        *) args+=("$1") ;;
    esac
    shift
done
[[ ${#args[@]} = "$count" ]] || invalid
set -- "${args[@]}"
destination=${!count}
# shellcheck source=formal/native/release/entry_archive/imports.sh
. "$(dirname "$0")/../entry_archive/imports.sh"
entry_setup
# shellcheck source=formal/native/crc64_machine/linked.sh
. "$native/crc64_machine/linked.sh"
driver=${MAKOTO_CRC_SCHEDULE:-$(literal_build release/crc_schedule)}
export MAKOTO_CRC_SCHEDULE="$driver"
digest() { "$driver" digest "$1"; }

# Freeze and hash each receipt once. The pin consumed by the checker
# covers the exact public bytes, including its proof directory.
echo '{}' >"$work/reports"
echo '{}' >"$work/pins"
record() {
    local hash
    archive "$2" "$1"
    hash=$(digest "$work/$1")
    jq -cS --arg key "$1" --arg hash "$hash" '.[$key]=$hash' "$work/pins" >"$work/next"
    mv "$work/next" "$work/pins"
    jq -cS --arg key "$1" --slurpfile report "$work/$1" '.[$key]=$report[0]' "$work/reports" >"$work/next"
    mv "$work/next" "$work/reports"
}
if [[ $phase = caller || $phase = machine ]]; then
    cp "$1/image" "$work/reference"
    cp "$1/core" "$work/core"
    record prepared "$2"; prepared=$record_dir
    if [[ $phase = machine ]]; then
        record assignment "$3"; assignment=$record_dir
        record caller "$4"; caller=$record_dir
        record entry "$5"; entry=$record_dir
        record lane "$6"; lane=$record_dir
        record wide "$7"; wide=$record_dir
        record suffix "$8"; suffix=$record_dir
        record frame "$9"
    else
        record frame "$3"
    fi
    image=$work/reference
else
    image=$1
    record frame "$2"
fi
frame=$record_dir
root=$frame/modules
case $phase in
    lane_tail|wide) record prior "$3"; prior=$record_dir ;;
    entry) record schedule "$3"; record prior "$4"; prior=$record_dir ;;
    suffix) record prior "$3"; prior=$record_dir; record entry "$4"; entry=$record_dir ;;
esac
if [[ -n $loadable ]]; then
    cp "$loadable" "$work/candidate"
    sh "$release/loadable_image.sh" --reference "$image" --candidate "$work/candidate" \
        --reference-receipt "$work/caller" --reference-receipt-sha256 "$(jq -er .caller "$work/pins")" \
        --out "$stage/loadable-image.json" >/dev/null
    image=$work/candidate
fi
symbol=_mk_crc64_xz_copy
crc64_collect
export MAKOTO_IMAGE_READER="$reader" MAKOTO_CRC64_MACHINE="$machine"
validated_frame "$root"
join_paths() { local IFS=:; printf '%s' "$*"; }
compile() {
    sh "$release/guard_observer/compile.sh" "$stage/$1.lean" "$stage" "$(join_paths "${search[@]}")"
}
verify_imports() {
    jq -cnS --arg phase "$1" --slurpfile bound "$2" --slurpfile compiled "$3" \
        '{$phase,bound:$bound[0],compiled:$compiled[0]}' >"$work/inputs"
    "$driver" imports "$work/inputs" >"$work/pair"
    "$MAKOTO_MODULE_IDENTITY" compare "$work/pair" >/dev/null
}
models() {
    sh "$release/crc_schedule/linked.sh" "$work/image" "$phase" "$@" >"$work/models"
    jq -er '.modules|to_entries[]|[.key,.value[0],.value[1]]|@tsv' "$work/models" >"$work/jobs"
}
projection() {
    [[ $1 =~ ^[0-9]+$ && $2 =~ ^[A-Za-z][A-Za-z_0-9]*$ ]] || return 1
    jq -ejr --argjson i "$1" --arg name "$2" \
        '.modules[$i]|select(.[1]==$name)|.[2]|select(type=="string")' "$work/models" >"$work/source"
}

read_proof() {
    local predecessor='' index owner name
    jq -cS --arg phase "$phase" --slurpfile pins "$work/pins" --arg table "$("$driver" table-digest "$work/table")" '
        .+{$phase}+($pins[0]|with_entries(.key+="_pin"))+{table_pin:$table}' "$work/reports" >"$work/facts"
    "$driver" bind "$work/code" "$work/facts" "$release/crc_schedule/contracts.json" "$work/image" >"$work/base"
    models
    search=("$stage" "$root" "$lib")
    cp "$work/frame.objects" "$work/bound"
    case $phase in
        lane_tail) predecessor=CrcReadSchedule ;;
        wide) predecessor=CrcReadLaneTail ;;
        entry)
            search=("$stage" "$prior" "$root" "$lib")
            generation prior "$prior/CrcReadLaneTail.olean"
            cp "$work/prior.objects" "$work/bound" ;;
        suffix)
            search=("$stage" "$entry" "$prior" "$root" "$lib")
            generation entry "$entry/CrcReadEntry.olean"
            cp "$work/entry.objects" "$work/bound" ;;
    esac
    while IFS=$'\t' read -r index owner name; do
        projection "$index" "$name"
        if [[ -n $predecessor ]]; then cmp "$work/source" "$prior/$name.lean" >&2; fi
        mv "$work/source" "$stage/$name.lean"
        compile "$name"
        if [[ $name = "$predecessor" ]]; then
            generation prior "$stage/$name.olean"
            cp "$work/prior.objects" "$work/bound"
            if [[ $phase = lane_tail ]]; then verify_imports schedule "$work/frame.objects" "$work/bound"; fi
            predecessor=
        fi
        endpoint=$name
    done <"$work/jobs"
    [[ -z $predecessor && -n $endpoint ]] || return 1
    jq -cS --slurpfile models "$work/models" '.+$models[0].detail' "$work/base" >"$work/report"
    filename=crc-read-${phase//_/-}.json
}

writer_projection() {
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
    MAKOTO_TERM_PROJECTION=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
    export MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_TERM_PROJECTION
    sh "$release/term_projection/linked.sh" "$work/image" "$work/core" crc-writer >"$work/writer"
    head -n 1 "$work/writer" >"$work/call"
    sed '1d' "$work/writer" >"$work/projected"
}

caller_proof() {
    local pc
    writer_projection
    jq -cnS --slurpfile pins "$work/pins" --slurpfile prior "$work/prepared" --slurpfile parent "$work/frame" \
        --arg image_sha256 "$(digest "$work/image")" --arg core "$(digest "$work/core")" '
        {ids:($pins[0]+{$image_sha256,$core}), prior:$prior[0],frame:$parent[0]}' >"$work/ids"
    "$MAKOTO_TERM_PROJECTION" crc-inputs "$work/ids" >"$work/base"
    search=("$prepared" "$prepared/imports" "$lib")
    generation prepared "$prepared/PreparedFrame.olean" "$prepared/PreparedFrameControls.olean"
    cp "$work/prepared.objects" "$work/bound"
    validated_frame "${search[@]}"
    "$reader" ranges "$work/image" "$work/core" >"$work/ranges"
    "$MAKOTO_CORE_TABLES" select "$work/core" "$native/frame_trace/writer.json" "$work/ranges" "$work/image" >"$work/selection"
    "$MAKOTO_FRAME_TRACE" seal_frame "$work/selection" "$work/body" actions >"$work/trace"
    jq -cS --rawfile audit "$native/core_axioms.lean.inc" '.+{$audit}' "$work/trace" >"$work/job"
    "$MAKOTO_TERM_PROJECTION" actions "$work/job" >"$work/actions"
    jq -ejr 'select(.[0]=="FrameSealActions") | .[1]' "$work/actions" >"$work/action-source"
    cmp "$work/action-source" "$root/FrameSealActions.lean" >&2
    pc=$(jq -er .pc "$work/call")
    sh "$release/term_projection/linked.sh" "$work/image" "$work/core" writer-controls "$pc" >"$work/controls"
    search=("$stage" "${search[@]}")
    endpoint=PreparedCrcCall
    filename="prepared-crc-call.json"
    cp "$work/projected" "$stage/$endpoint.lean"
    compile "$endpoint"
    jq -ceS --slurpfile call "$work/call" --slurpfile edits "$work/controls" \
        '.+{call:$call[0],rejected_changes:$edits[0]}' "$work/base" >"$work/report"
}

machine_proof() {
    local index owner name dir
    # Re-resolve the caller, assignment and both reader endpoints before
    # selecting a single shared copy of each dependency for this stage.
    first=("$caller" "$prepared" "$prepared/imports" "$lib")
    second=("$assignment" "$assignment/imports" "$lib")
    third=("$suffix" "$entry" "$lane" "$root" "$lib")
    fourth=("$wide" "$root" "$lib")
    search=("${first[@]}")
    generation caller "$caller/PreparedCrcCall.olean"
    search=("${second[@]}")
    generation assignment "$assignment/PreparedAssign.olean" "$assignment/PreparedAssignControls.olean"
    search=("${third[@]}")
    generation suffix "$suffix/CrcReadSuffix.olean"
    search=("${fourth[@]}")
    generation wide "$wide/CrcWideResult.olean"
    writer_projection
    jq -ceS --slurpfile pins "$work/pins" --slurpfile call "$work/call" --slurpfile meta "$work/meta" \
        --arg reference "$(digest "$work/reference")" --arg core "$(digest "$work/core")" \
        --arg table "$("$driver" table-digest "$work/table")" '
        .+{pins:$pins[0],$reference,$core,packaging:null,call:$call[0],target:$meta[0].start,$table}' \
        "$work/reports" >"$work/facts"
    if [[ -n $loadable ]]; then
        jq -ceS --slurpfile packaging "$stage/loadable-image.json" --arg comparison "$(digest "$stage/loadable-image.json")" \
            '.+{packaging:$packaging[0],$comparison}' "$work/facts" >"$work/packaged"
        mv "$work/packaged" "$work/facts"
    fi
    endpoint=PreparedCrcMachine
    filename="prepared-crc-machine.json"
    "$driver" machine "$work/code" "$work/facts" "$release/prepared_crc_machine.lean.inc" "$work/image" >"$work/packet"
    head -n 1 "$work/packet" >"$work/report"
    sed '1d' "$work/packet" >"$stage/$endpoint.lean"
    models "$work/projected"
    while IFS=$'\t' read -r index owner name; do
        case $owner in
            caller) dir=$caller ;;
            assignment) dir=$assignment ;;
            wide) dir=$wide ;;
            entry) dir=$entry ;;
            suffix) dir=$suffix ;;
            *) exit 1 ;;
        esac
        projection "$index" "$name"
        cmp "$work/source" "$dir/$name.lean" >&2
    done <"$work/jobs"
    merge_imports "$work/caller.objects" "$work/assignment.objects" "$work/suffix.objects" "$work/wide.objects"
    search=("$stage" "$stage/imports" "$lib")
    validated_frame "${search[@]}"
    cp "$release/prepared_crc_return.lean.inc" "$stage/PreparedCrcReturn.lean"
    cp "$release/crc_read_observations.lean.inc" "$stage/CrcReadObservations.lean"
    cp "$release/crc_full_read.lean.inc" "$stage/CrcFullRead.lean"
    for name in PreparedCrcReturn CrcReadObservations CrcFullRead "$endpoint"; do compile "$name"; done
}

case $phase in
    caller) caller_proof ;;
    machine) machine_proof ;;
    *) read_proof ;;
esac
archive_resolve "$stage/$endpoint.olean" >"$work/compiled"
verify_imports "$phase" "$work/bound" "$work/compiled"
echo '{}' >"$work/detail"
if [[ $phase = machine ]]; then
    archive_stale "$stage"
    jq -cn --rawfile stale "$work/stale" '{changed_object_control:$stale}' >"$work/detail"
elif [[ $phase = suffix ]]; then
    jq -ejr '.controls' "$work/models" >"$stage/CrcReadSuffixControls.lean"
    compile CrcReadSuffixControls
    hash=$(digest "$stage/CrcReadSuffixControls.lean")
    jq -cn --arg hash "$hash" '{mutation_source_sha256:$hash}' >"$work/detail"
fi
jq -ceS --arg leaf "${stage##*/}" --arg phase "$phase" --arg name "$endpoint" \
    --slurpfile detail "$work/detail" --slurpfile modules "$work/compiled" '
    . + $detail[0] + {proof_directory:$leaf,compiled_modules:$modules[0]}
    + if ($phase=="wide" or $phase=="machine") then {} else
        {proof_sha256:($modules[0][$name].source_sha256 // error("no endpoint"))} end' \
    "$work/report" >"$work/result"
publish_entry "$filename"
