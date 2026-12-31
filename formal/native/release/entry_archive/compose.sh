#!/usr/bin/env bash
# Resolve the two import closures on their original Lean search paths.
# Makoto checks both receipts and chooses which verified files to link.
set -euo pipefail
export LC_ALL=C
mode=${1-}
shift
case $mode in
    frame) usage='prepared_frame.sh PUBLIC TEXT START SEAL PREPARED IMPORTS OUT'
        count=7 endpoint=PreparedFrame ;;
    assign) usage='prepared_assign.sh ASSIGNMENT PREPARED IMPORTS OUT'
        count=4 endpoint=PreparedAssign ;;
    *) exit 2 ;;
esac
invalid() { echo "usage: $usage" >&2; exit 2; }
for arg in "$@"; do
    case $arg in
        -h|--help) echo "usage: $usage"; exit 0 ;;
        ''|-*) invalid ;;
    esac
done
[[ $# = "$count" ]] || invalid
destination=${!count}
# shellcheck source=formal/native/release/entry_archive/imports.sh
. "$(dirname "$0")/imports.sh"
entry_setup
if [[ $mode = frame ]]; then
    archive "$1" public; utf=$record_dir
    archive "$2" text; writer=$record_dir
    archive "$3" start; init=$record_dir
    archive "$4" seal; end=$record_dir
    shift 4
else
    archive "$1" assignment; assignment=$record_dir
    shift
fi
archive "$1" prepared; prepared=$record_dir
archive "$2" frame; frame=$record_dir
root=$frame/modules
"$entry_reader" "$mode-request" "$work" "$release/prepared_frame.lean.inc" >"$work/receipt"

if [[ $mode = frame ]]; then
    validated_frame "$root"
    first=("$prepared" "$init" "$init/bits" "$end" "$end/callee" "$writer" "$writer/span"
        "$utf" "$utf/full-word" "$lib" "$utf/block" "$utf/block/words")
    second=("$root")
    search=("${first[@]}")
    archive_compare "$work/prepared" "$prepared"
    cp "$work/objects" "$work/prepared.objects"
    other=frame
else
    first=("$prepared" "$prepared/imports" "$lib")
    second=("$assignment" "$prepared/imports" "$lib")
    search=("${first[@]}")
    generation prepared "$prepared/PreparedFrame.olean" "$prepared/PreparedFrameControls.olean"
    search=("${second[@]}")
    generation assignment "$assignment/TextAssignResult.olean" "$assignment/TextAssignControl.olean"
    other=assignment
fi
merge_imports "$work/prepared.objects" "$work/$other.objects"
search=("$stage" "$stage/imports" "$lib")
if [[ $mode = assign ]]; then
    validated_frame "${first[@]}"
else
    validated_frame "${search[@]}"
fi
control=${endpoint}Controls
compile() {
    cp "$release/prepared_$2.lean.inc" "$stage/$1.lean"
    sh "$release/guard_observer/compile.sh" "$stage/$1.lean" "$stage" "$stage:$stage/imports:$lib"
}
compile "$endpoint" "$mode"
compile "$control" "${mode}_controls"
archive_resolve "$stage/$endpoint.olean" "$stage/$control.olean" >"$work/resolved"
jq -scS . "$work/bound" "$work/resolved" >"$work/closure"
"$entry_reader" "$mode-imports" "$work/closure" >"$work/expected"
jq -cS --arg endpoint "$endpoint" --arg control "$control" 'del(.[$endpoint],.[$control])' \
    "$work/resolved" >"$work/used"
compare "$work/expected" "$work/used"
archive_stale "$stage"
jq -ceS --arg name "$endpoint" --arg control "$control" --arg leaf "${stage##*/}" \
    --rawfile stale "$work/stale" --slurpfile merged "$work/merge" --slurpfile modules "$work/resolved" '
    . + {proof_directory:$leaf,shared_modules:$merged[0][1],compiled_modules:$modules[0],
         proof_sha256:$modules[0][$name].source_sha256,control_sha256:$modules[0][$control].source_sha256,
         stale_module_control:$stale}
    + if $name=="PreparedFrame" then {input_modules:($merged[0][0]|length)} else {} end' \
    "$work/receipt" >"$work/result"
filename=prepared-$mode.json
publish_entry "$filename"
