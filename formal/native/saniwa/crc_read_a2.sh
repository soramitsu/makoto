#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Export or check two closed hardware CRC read statements.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
lean_project=$(cd "$here/../../lean" && pwd -P)
library=$lean_project/.lake/build/lib/lean
# shellcheck source=concrete_receipts/operations.sh
source "$here/concrete_receipts/operations.sh"
usage() {
    echo 'usage: bash crc_read_a2.sh --image FILE --core FILE --ofuda FILE --proof RECEIPT --out DIR [--evidence DIR]'
}
bad() { usage >&2; exit 2; }
image='' core='' ofuda='' proof='' out='' evidence=''
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --image|--core|--ofuda|--proof|--out|--evidence)
            (( $# >= 2 )) && [[ $2 && $2 != --* ]] || bad
            key=$1 value=$2
            shift 2 ;;
        --*=*) key=${1%%=*} value=${1#*=}; shift; [[ $value ]] || bad ;;
        *) bad ;;
    esac
    case $key in
        --image) image=$value ;;
        --core) core=$value ;;
        --ofuda) ofuda=$value ;;
        --proof) proof=$value ;;
        --out) out=$value ;;
        --evidence) evidence=$value ;;
        *) bad ;;
    esac
done
[[ $image && $core && $ofuda && $proof && $out ]] || bad
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
proof=$(realpath "$proof")
kind=crc basis=HardwareCrcBasis
labels=(exists returns)
start_concrete
verify=$work/verify

prepare_inputs() {
    local job=$1 tree
    mkdir "$job"
    "$checker" snapshot "$proof" "$job/receipt"
    tree=$("$receipts" archive "$proof" "$job/receipt")
    "$checker" snapshot "$image" "$job/image"
    "$checker" snapshot "$core" "$job/core"
    "$checker" snapshot "$ofuda" "$job/ofuda"
    "$image_reader" index "$job/image" >"$job/index"
    "$receipts" crc-inputs "$job/image" "$job/core" "$job/ofuda" "$job/receipt" "$job/index" >"$job/machine"
    import_roots=("$tree" "$tree/imports" "$library")
    bash "$here/../release/module_identity/resolve.sh" -I "$tree" -I "$tree/imports" -I "$library" \
        -- "$tree/CrcFullRead.olean" >"$job/modules"
    "$checker" snapshot "$here/../release/crc_full_read.lean.inc" "$job/source"
    "$receipts" closure crc "$job/receipt" "$job/modules" "$job/source" >"$job/closure"
    "$checker" models crc "$job/source" "$job"
}

# shellcheck source=readers.sh
source "$here/readers.sh"
image_reader=${MAKOTO_IMAGE_READER:-$(build_reader image)}
MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(build_reader release/module_identity)}
export MAKOTO_MODULE_IDENTITY
prepare_inputs "$work/producer"
run_concrete tools >"$tools"
obtain_objects
prepare_inputs "$verify"
replay_objects
publish_concrete crc-read-a2.json
echo 'Saniwa accepted hardware CRC progress and every normal return.'
