#!/bin/sh
# Prove the initializer, the final dispatch, or their prepared caller.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
lean=$(CDPATH='' cd -- "$here/../../lean" && pwd -P)
usage() {
    echo 'usage: prepared_seal.sh --start PUBLIC TEXT BENCHMARK OUT [--benchmark-core PROGRAM]'
    echo '       prepared_seal.sh --seal INPUTS OUT'
    echo '       prepared_seal.sh PUBLIC TEXT START SEAL BENCHMARK PROGRAM OUT'
}
bad() { usage >&2; exit 2; }
mode=join program=''
# Keep option placement independent of the positional file arguments.
n=$#
while [ "$n" -gt 0 ]; do
    n=$((n-1))
    case $1 in
        -h|--help) usage; exit 0 ;;
        --seal|--start)
            [ "$mode" = join ] || bad
            mode=${1#--}; shift ;;
        --benchmark-core)
            [ "$n" -gt 0 ] && [ -n "$2" ] || bad
            program=$2; shift 2; n=$((n-1)) ;;
        --) shift; break ;;
        -*) bad ;;
        *) p=$1; shift; set -- "$@" "$p" ;;
    esac
done
case $mode in
    start)
        [ "$#" = 4 ] || bad
        benchmark=$3 out=$4
        if [ -z "$program" ]; then program=$(dirname "$benchmark")/benchmark.core.json; fi ;;
    seal)
        [ "$#" = 2 ] && [ -z "$program" ] || bad
        inputs=$1 out=$2 filename=encoder-seal.json ;;
    join)
        [ "$#" = 7 ] && [ -z "$program" ] || bad
        benchmark=$5 program=$6 out=$7 ;;
esac
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
tmp=$(mktemp -d "$out/.encoder-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
work=$tmp/work
stage=$tmp/proofs-${tmp##*-}
mkdir "$work" "$stage" "$work/inputs"
build() {
    package=${1##*/}
    mkdir "$tmp/$package"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build >&2
    echo "$tmp/$package/target/debug/${2:-$package}"
}
checker=${MAKOTO_ENCODER_BINDING:-$(build encoder encoder_binding)}

: > "$work/replay"
: > "$work/imports"
archive() {
    cp "$2" "$work/$1"
    archive_name=$("$checker" archive "$work/$1")
    receipt=$(realpath "$2")
    parent=$(dirname "$receipt")
    folder=$parent/$archive_name
    cp "$folder/$(basename "$2")" "$work/$1-copy"
    ln -s "$folder" "$work/$1-folder"
    printf '%s\n' "$1" >> "$work/imports"
}
if [ "$mode" != seal ]; then
    archive public "$1"
    archive text "$2"
    inputs=$work/public-folder/inputs
    cp "$benchmark" "$work/benchmark"
    cp "$program" "$work/program"
    if [ "$mode" = join ]; then
        archive start "$3"
        archive seal "$4"
    fi
fi
for file in image core artifact ofuda source-replay.jsonl; do
    cp "$inputs/$file" "$work/inputs/$file"
done
if [ "$mode" != join ]; then cp "$inputs/definitions" "$work/inputs/definitions"; fi
tables=${MAKOTO_CORE_TABLES:-$(build ../core_tables)}
reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
revision=${MAKOTO_REVISION:-$(build revision)}
export MAKOTO_IMAGE_READER="$reader" MAKOTO_CORE_TABLES="$tables"
(
    cd "$work/inputs"
    "$tables" source core artifact ofuda source-replay.jsonl > ../identity
    "$checker" canonical core > ../core
    "$checker" canonical artifact > ../artifact
    "$tables" compare ../core ../artifact > ../transfer
    "$reader" linked image core image artifact > ../linked
    "$reader" ranges image core > ../ranges
    "$revision" binding ../identity ../linked ../transfer > ../signed
)
reject() {
    if "$checker" "$1" "$work/altered" > "$work/output" 2> "$work/error"; then
        echo "accepted changed $2" >&2
        exit 1
    fi
    if [ -n "$3" ]; then grep -Fq "$3" "$work/error"; fi
}
if [ "$mode" != join ]; then
    "$checker" "$mode-ids" "$work/inputs/core" > "$work/ids"
fi
case $mode in
    start)
        filename=encoder-start.json
        mkdir "$stage/bits"
        "$checker" prepared "$work/program" > "$work/layout"
        "$checker" alter "$work/program" text > "$work/altered"
        reject prepared 'Text operand' '' ;;
    join)
        filename=prepared-seal.json
        "$checker" return "$work/program" > "$work/result"
        "$checker" alter "$work/program" arms > "$work/arms"
        "$checker" return "$work/arms" > "$work/control"
        "$checker" alter "$work/arms" destination > "$work/altered"
        reject return 'seal destination' 'different prepared seal scrutinee'
        "$checker" alter "$work/program" schema > "$work/altered"
        reject prepared 'seal schema' 'wrong prepared arguments for seal' ;;
esac
"$checker" admit "$mode" "$work" > "$work/admitted"
lib=$lean/.lake/build/lib/lean
if [ "$mode" != seal ]; then
    base=$(realpath "$work/public-folder")
    writer=$(realpath "$work/text-folder")
    printf '%s\n' "$base" "$base/full-word" "$lib" "$base/block" "$base/block/words" > "$work/base"
fi
case $mode in
    start)
        "$checker" start-code "$work/code" "$work/address" > "$work/cases"
        bash "$here/encoder/project.sh" start "$work" "$checker"
        "$checker" start "$work/projection" "$here/frame_primitives.lean.inc" "$here/encoder_start_bits.lean.inc" \
            "$here/encoder_start.lean.inc" "$here/encoder_start_control.lean.inc" > "$work/sources"
        cp "$here/prepared_start.lean.inc" "$work/PreparedStart"
        cp "$work/base" "$work/public-paths"
        printf '%s\n' "$stage" "$stage/bits" "$writer" "$writer/span" > "$work/paths"
        cat "$work/base" >> "$work/paths"
        set -- StartOffset bits/StartBits EncoderStart StartControls StartSourceControl PreparedStart ;;
    seal)
        mkdir "$stage/MakotoPkg" "$stage/callee"
        cp "$work/inputs/definitions" "$stage/MakotoPkg/Defs.lean"
        printf '%s\n' "$stage" "$stage/callee" "$lib" > "$work/paths"
        (
            cd "$lean"
            export LEAN_PATH="$stage:$stage/callee:$lib"
            lean -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 -DwarningAsError=true \
                -R "$stage" -o "$stage/MakotoPkg/Defs.olean" "$stage/MakotoPkg/Defs.lean"
            leanchecker MakotoPkg.Defs
        )
        bash "$here/encoder/project.sh" seal "$work" "$checker"
        "$checker" seal "$work/projection" "$work/code" "$work/child" "$here/encoder_seal_machine.lean.inc" \
            "$here/encoder_seal_result.lean.inc" "$here/encoder_seal_controls.lean.inc" > "$work/sources"
        cp "$here/../Flow.lean" "$work/Flow"
        set -- Flow FramePrimitiveProjection callee/SealWriterRefusal SealDispatch EncoderSealResult SealControls ;;
    join)
        init=$(realpath "$work/start-folder")
        end=$(realpath "$work/seal-folder")
        printf '%s\n' "$init/bits" "$end/callee" > "$work/replay"
        printf '%s\n' "$stage" "$init" "$init/bits" "$end" "$end/callee" "$writer" "$writer/span" > "$work/paths"
        cat "$work/base" >> "$work/paths"
        echo '{}' > "$work/sources"
        "$checker" render SOURCE_RETURN "$here/prepared_seal.lean.inc" "$work/result" > "$work/PreparedSeal"
        "$checker" render CHANGED_RETURN "$here/prepared_seal_controls.lean.inc" "$work/control" > "$work/PreparedSealControls"
        set -- PreparedSeal PreparedSealControls ;;
esac
bash "$here/encoder/replay.sh" "$work" "$stage" "$@"
"$checker" complete "$mode" "$work" "${stage##*/}" > "$tmp/$filename"
cp "$tmp/$filename" "$stage/$filename"
[ ! -e "$out/${stage##*/}" ] && [ ! -d "$out/$filename" ] || exit 1
mv "$stage" "$out/"
mv -f "$tmp/$filename" "$out/$filename"
if [ "$mode" = start ]; then
    jq -r '"\(.entry) \(.entry_words) \(.returned_bytes) \(.native_mutations|length)"' "$out/$filename"
else
    jq -r '.theorem' "$out/$filename"
fi
