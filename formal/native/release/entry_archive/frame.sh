#!/usr/bin/env bash
# Qualify the imports used by the signed frame success theorem.
set -euo pipefail
export LC_ALL=C
usage() { echo 'usage: frame_success_imports.sh FRAME PREPARED OUT'; }
for arg in "$@"; do
    case $arg in
        -h|--help) usage; exit 0 ;;
        ''|-*) usage >&2; exit 2 ;;
    esac
done
[[ $# = 3 ]] || { usage >&2; exit 2; }
destination=$3
# shellcheck source=formal/native/release/entry_archive/imports.sh
. "$(dirname "$0")/imports.sh"
# shellcheck source=formal/native/release/entry_archive/rebuild.sh
. "$(dirname "$0")/rebuild.sh"
entry_setup
checker=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
archive "$2" prepared
cp "$1" "$work/outer"
leaf=$("$checker" archive "$work/outer")
[[ $leaf = proofs-* ]] || exit 1
frame=$(cd "$(dirname "$1")/$leaf" && pwd -P)
inputs=$frame/inputs
success=$frame/success
writers=$frame/writers
primitives=$frame/primitives
linked=$frame/native-frame
crc=$frame/native/crc-copy
cp "$frame/${1##*/}" "$work/inner"
cp "$linked/frame-caller.json" "$work/caller"
cp "$linked/frame-success-crc.json" "$work/native_frame"
cp "$crc/crc64-copy-result.json" "$work/native_crc"
cp "$success/frame-success.json" "$work/success"
cp "$frame/word/frame-word.json" "$work/word"
cp "$writers/header-writer.json" "$work/writers"
cp "$frame/header/header-source.json" "$work/headers"
cp "$primitives/frame-primitives.json" "$work/primitives"
cp "$writers/physical/link-slot-header.json" "$work/physical"
cp "$inputs/image" "$work/image"
image=$work/image
# shellcheck source=formal/native/release/frame_checks/binding.sh
. "$release/frame_checks/binding.sh"
"$entry_reader" frame-inputs "$work" >"$work/inputs"

# Four audit objects were copied into the signed archive without their
# Lean text. Recover the source from the pinned project and check each
# duplicate against the owning generation before resolving the imports.
overlay=$work/overlay
mkdir -p "$overlay/audit/Norito"
for part in Contract Machine Residual Schedule; do
    stem=audit/Norito/Crc64$part
    owner=$crc/machine
    if [[ $part = Contract ]]; then owner=$primitives; fi
    cp "$linked/$stem.olean" "$overlay/$stem.olean"
    cmp "$owner/$stem.olean" "$overlay/$stem.olean" >&2
    cp "$formal/$stem.lean" "$overlay/$stem.lean"
done
search=("$overlay" "$linked" "$success" "$success/seal_frame-actions" "$success/seal_frame-domain"
    "$success/write_frame-actions" "$success/write_frame-domain" "$frame/word" "$frame/word/native"
    "$writers" "$writers/Plain" "$writers/Padded" "$writers/word" "$writers/bits" "$writers/seal_frame"
    "$writers/write_frame" "$writers/physical/Plain" "$writers/physical/Padded" "$frame/header"
    "$primitives" "$primitives/offset" "$primitives/crc" "$crc" "$crc/machine" "$frame/native/direct-qualified" "$lib")
archive_resolve "$linked/FrameSuccessCrc.olean" >"$work/compiled"
jq -cS --slurpfile observed "$work/compiled" '[.prepared.compiled_modules,$observed[0]]' "$work/inputs" >"$work/groups"
"$entry_reader" merge "$work/groups" >"$work/intersection"
jq -ce '.[1]' "$work/intersection" >"$work/shared"
root=$stage/modules
generated=$work/generated
mkdir -p "$root" "$generated" "$work/origins" "$work/physical-cnf"
jq -er 'to_entries[] | [.key,.value.object_sha256,.value.source_sha256] | @tsv' "$work/compiled" >"$work/list"
while IFS=$'\t' read -r name object_hash source_hash; do
    [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] || exit 1
    rel=${name//.//}
    dir=
    for folder in "${search[@]}"; do
        if [[ -f $folder/$rel.olean ]] && confirm "$suite" check-hash "$folder/$rel.olean" "$object_hash" 2>/dev/null; then
            dir=$folder
            break
        fi
    done
    [[ -n $dir ]] || exit 1
    target=$root/$rel
    mkdir -p "${target%/*}"
    cp "$dir/$rel.olean" "$target.olean"
    dirname "$dir/$rel.olean" >"$work/origins/$name"
    if [[ $dir = "$lib" ]]; then dir=$formal; fi
    cp "$dir/$rel.lean" "$target.lean"
    confirm "$suite" check-hash "$target.lean" "$source_hash"
    case $name in
        audit.*|Makoto.*)
            mkdir -p "$generated/${rel%/*}"
            cp "$formal/$rel.lean" "$generated/$rel.lean" ;;
    esac
done <"$work/list"
search=("$root")
archive_resolve "$root/FrameSuccessCrc.olean" >"$work/resolved"
compare "$work/compiled" "$work/resolved"

# Reconstruct the machine and caller sources independently of the archive.
machine=${MAKOTO_CRC64_MACHINE:-$(literal_build crc64_machine)}
binding=${MAKOTO_CRC_BINDINGS:-$(literal_build release/crc_bindings)}
marks=${MAKOTO_LINK_MARKS:-$(literal_build release/link_marks)}
export MAKOTO_FRAME_CHECKS="$checker"
bash "$release/header_writer.sh" --primitive-modules "$image" "$core" >"$work/primitive"
jq -ejr '.FramePrimitiveProjection' "$work/primitive" >"$generated/FramePrimitiveProjection.lean"
printf '["_mk_crc64_xz_copy"]' >"$work/key"
"$MAKOTO_IMAGE_READER" code "$image" "$work/key" >"$work/links"
"$machine" bind "$image" "$work/key" "$work/links" >"$work/bound-code"
tail -n +2 "$work/bound-code" >"$work/code"
"$machine" layout "$work/code" >"$work/layout"
"$binding" layout "$work/code" "$work/layout" >"$work/schedule"
jq -ce '.window' "$work/schedule" >"$work/window"
"$marks" --crc-vec "$work/code" "$work/window" "$release/link_marks/CrcVector.lean.inc" \
    "$release/link_marks/CrcBlock.lean.inc" >"$work/vector"
jq -ejr '.[0]' "$work/vector" >"$generated/CrcCopyVector.lean"
cp "$native/Flow.lean" "$generated/Flow.lean"
{ printf 'import Flow\n'; cat "$release/guards.lean.inc"; } >"$generated/GuardModel.lean"
cp "$release/link_register.lean.inc" "$generated/LinkRegister.lean"
cp "$release/link_slot_memory.lean.inc" "$generated/LinkSlotMemory.lean"
cp "$release/link_slot_memory_crc.lean.inc" "$generated/CrcCopySlotModel.lean"
cp "$release/header_wire.lean.inc" "$generated/HeaderWire.lean"
mkdir -p "$generated/MakotoPkg"
cp "$work/definitions" "$generated/MakotoPkg/Defs.lean"
cp "$release/frame_success_crc.lean.inc" "$generated/FrameSuccessCrc.lean"
cp "$release/frame_success_calls.lean.inc" "$generated/FrameSuccessCalls.lean"
cp "$release/frame_success_physical.lean.inc" "$generated/FrameSuccessPhysical.lean"
cp "$release/frame_success_link.lean.inc" "$generated/FrameSuccessLink.lean"
jq -cn --rawfile template "$release/frame_success.lean.inc" '{$template}' >"$work/parts"
"$MAKOTO_TERM_PROJECTION" parts "$work/parts" >"$generated/FrameSuccessParts.lean"
"$MAKOTO_CORE_TABLES" select "$core" "$native/frame_trace/writer.json" "$work/ranges" "$image" >"$work/table"
for mode in seal_frame write_frame; do
    for task in actions admission; do
        if [[ $task = actions ]]; then
            "$MAKOTO_FRAME_TRACE" "$mode" "$work/table" "$work/links" actions >"$work/trace"
        else
            jq -cn --arg mode "$mode" '{seal:($mode=="seal_frame")}' >"$work/trace"
        fi
        jq -ceS --rawfile audit "$native/core_axioms.lean.inc" '.+{$audit}' "$work/trace" >"$work/job"
        "$MAKOTO_TERM_PROJECTION" "$task" "$work/job" >"$work/packet"
        name=$(jq -er '.[0]' "$work/packet")
        [[ $name =~ ^Frame(Seal|Copy)(Actions|Admission)$ ]] || exit 1
        jq -ejr '.[1]' "$work/packet" >"$generated/$name.lean"
    done
done
ln -s "$success" "$work/success-sources"
ln -s "$writers" "$work/writer-sources"
jq -er '.paths[].module' "$work/physical" >"$work/physical-list"
while IFS= read -r name; do
    [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || exit 1
    origin=$(cat "$work/origins/$name")
    cp "$origin/problem.cnf" "$work/physical-cnf/$name"
done <"$work/physical-list"
jq -acS --slurpfile shared "$work/shared" --slurpfile compiled "$work/compiled" \
    '.+{shared:$shared[0],compiled:$compiled[0]}' "$work/inputs" >"$work/request"
"$entry_reader" assertions "$work/request" "$work" >"$work/assertions"
jq -er 'keys[]' "$work/assertions" >"$work/sat-list"
while IFS= read -r name; do
    origin=$(cat "$work/origins/$name")
    dest=$stage/assertions/$name
    mkdir -p "$dest"
    cp "$origin/problem.cnf" "$origin/refutation.lrat" "$dest/"
done <"$work/sat-list"

rebuild_archive "$root" "$work/compiled" "$work/assertions"
(cd "$formal"; LEAN_PATH=$root leanchecker FrameSuccessCrc)
archive_stale "$root"
jq -ceS --rawfile stale "$work/stale" --arg leaf "${stage##*/}" --slurpfile sat "$work/assertions" '
    {proof_directory:$leaf,theorem:.outer.entries["frame::seal_frame"],signed:.signed,image_sha256:.ids.image_sha256,
     compiled_modules:.compiled,prepared_common_modules:.shared,recompiled_modules:(.compiled|keys),
     assertions:$sat[0],stale_module_control:$stale,frame_receipt_sha256:.hashes.outer,
     prepared_receipt_sha256:.hashes.prepared,physical_crc_receipt_sha256:.hashes.native_crc}' \
    "$work/request" >"$work/result"
"$entry_reader" manifest "$work/result" "$stage" >"$work/inventory"
archive_resolve "$root/FrameSuccessCrc.olean" >"$work/resolved"
compare "$work/inventory" "$work/resolved"
publish_entry frame-success-imports.json >/dev/null
jq -r '"\(.compiled_modules|length) compiled modules, \(.assertions|length) independently replayed SAT assertions"' \
    "$out/frame-success-imports.json"
