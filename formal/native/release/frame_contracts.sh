#!/usr/bin/env bash
# Recheck the two private writer results and all eight public frame functions.
set -euo pipefail
export LC_ALL=C
native=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$native/../.." && pwd -P)
usage() {
    echo 'usage: bash frame_contracts.sh RELEASE OUTPUT [--source-replay JSONL] [--crc-proof DIRECTORY]'
    echo '       [--kamotsu EXECUTABLE] [--package PATH] [--policy FILE --reviews DIRECTORY]'
}
invalid() { usage >&2; exit 2; }
source_log=''
cached=''
policy=''
reviews=''
compiler=${KAMOTSU:-kamotsu}
package=$root/libraries/norito
args=()
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) [[ $# -gt 1 && $2 != -* ]] || invalid; key=$1; shift; value=$1 ;;
        -*) invalid ;;
        *) args+=("$1"); shift; continue ;;
    esac
    [[ -n $value ]] || invalid
    case $key in
        --kamotsu) compiler=$value ;;
        --package) package=$value ;;
        --crc-proof) cached=$value ;;
        --source-replay) source_log=$value ;;
        --reviews) reviews=$value ;;
        --policy) policy=$value ;;
        *) invalid ;;
    esac
    shift
done
[[ ${#args[@]} = 2 ]] || invalid
flags=()
if [[ -n $policy || -n $reviews ]]; then
    [[ -n $policy && -n $reviews && -z $source_log ]] || invalid
    flags=(--policy "$(realpath "$policy")" --reviews "$(realpath "$reviews")")
fi
source_path=$(realpath "${args[0]}")
mkdir -p -- "${args[1]}"
out=$(cd "${args[1]}" && pwd -P)
work=$(mktemp -d "$out/.checking-XXXXXXXX")
stage=''
cleanup() {
    rm -rf "$work"
    if [[ -n $stage ]]; then rm -rf "$stage"; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_FRAME_CHECKS=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
export MAKOTO_FRAME_CHECKS
checks=$MAKOTO_FRAME_CHECKS
owner=''
if [[ -d $source_path && -f $source_path/build/build.json ]]; then
    archive=$source_path
else
    owner=$source_path
    if [[ -d $owner ]]; then owner=$owner/release.json; fi
    cp "$owner" "$work/owner"
    leaf=$("$checks" archive "$work/owner")
    [[ $leaf != . ]] || { echo 'the owner names no archive' >&2; exit 1; }
    archive=$(dirname "$owner")/$leaf
fi
stage=$(mktemp -d "$out/proofs-XXXXXXXX")
inputs=$stage/inputs
mkdir "$inputs"
cp "$archive/build/library.dylib" "$inputs/image"
cp "$archive/build/library.core.json" "$inputs/core"
cp "$archive/source/norito.core" "$inputs/artifact"
cp "$archive/source/norito.ofuda" "$inputs/ofuda"
cp "$archive/PackageDefs.lean" "$inputs/definitions"
cp "$archive/build/build.json" "$inputs/build"
if [[ -n $owner ]]; then
    "$checks" parent "$stage" "$work/owner" >"$work/build"
else
    "$checks" build "$stage" >"$work/build"
fi
log=$inputs/source-replay.jsonl
if [[ -n $source_log ]]; then
    cp "$source_log" "$log"
elif [[ -z $policy && -f $archive/source-replay.log ]] &&
    awk 'NF {valid=($0 ~ /^[[:space:]]*[{]/); exit} END {exit !valid}' "$archive/source-replay.log"; then
    cp "$archive/source-replay.log" "$log"
else
    if [[ $compiler = */* ]]; then compiler=$(realpath "$compiler"); fi
    package=$(cd "$package" && pwd -P)
    (cd "$root" && "$compiler" --message-format json --package "$package" verify \
        "$inputs/ofuda" "$inputs/artifact" ${flags[@]+"${flags[@]}"}) >"$log"
fi

# Share the native readers across stages. The symbolic interpreter
# supplies the two independent primitive projections and word stores.
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_HEADER_RECEIPTS=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
MAKOTO_TERM_PROJECTION=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
MAKOTO_SIGNED=${MAKOTO_SIGNED:-$(literal_build release/signed)}
MAKOTO_STREAMING_CRC=${MAKOTO_STREAMING_CRC:-$(literal_build release/streaming_crc)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_HEADER_RECEIPTS
export MAKOTO_TERM_PROJECTION MAKOTO_SIGNED MAKOTO_STREAMING_CRC
sh "$release/header_contract.sh" --stage "$inputs/image" "$inputs/core" "$inputs/artifact" \
    "$inputs/ofuda" "$inputs/definitions" "$log" "$stage/header"
bash "$release/header_writer.sh" --frame-entries "$stage"
bash "$release/frame_checks/replay.sh" success "$stage" "$stage/success"
sh "$release/streaming_range_contract.sh" --range-only --image "$inputs/image" \
    --core "$inputs/core" --out "$stage/range"
sh "$release/streaming_range_contract.sh" --image "$inputs/image" --core "$inputs/core" \
    --defs "$inputs/definitions" --native "$stage/range" --out "$stage/range-source"
"$checks" partial "$stage" >"$work/partial"

direct=$stage/native/direct-qualified
crc=$stage/native/crc-copy
if [[ -z $cached ]]; then
    sh "$release/link_slot_memory.sh" --models-only "$direct"
    sh "$release/crc64_memory.sh" "$inputs/image" "$direct" "$crc"
else
    cached=$(cd "$cached" && pwd -P)
    mkdir -p "$direct"
    cp -RL "$cached" "$crc"
    for name in Flow GuardModel LinkRegister LinkSlotMemory; do
        cp "$cached/../direct-qualified/$name.lean" "$cached/../direct-qualified/$name.olean" "$direct/"
    done
fi
bash "$release/frame_checks/replay.sh" crc --prior "$work/partial" "$stage" "$crc" "$stage/native-frame"
"$checks" linked "$stage" >"$work/linked"
bash "$release/frame_checks/replay.sh" open --prior "$work/linked" "$stage" "$stage/frame-reader"

# Bind the final receipt to exactly the files seen by the two caller proofs.
"$checks" partial "$stage" >"$work/after"
cmp "$work/partial" "$work/after"
"$checks" linked "$stage" >"$work/after"
cmp "$work/linked" "$work/after"
if [[ -n $owner ]]; then cmp "$owner" "$work/owner"; fi
"$checks" complete "$stage" >"$stage/frame-contracts.json"
jq -aeS --arg leaf "${stage##*/}" '.proof_directory=$leaf' "$stage/frame-contracts.json" >"$work/report"
[[ ! -d $out/frame-contracts.json ]] || { echo "$out/frame-contracts.json is a directory" >&2; exit 1; }
mv "$work/report" "$out/frame-contracts.json"
stage=''
jq -r '"Checked \(.entries|length) signed public frame results, both public writer outcomes and both private frame writers against the reproduced native code."' "$out/frame-contracts.json"
