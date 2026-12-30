#!/bin/sh
# Launch the independent decoders and compile the saved-link-slot proofs.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: link_slot_memory_package.sh [--summary-only] [--require-complete] [--progress DIR] [--release FILE] IMAGE CORE GUARDS OUT'
    echo '       link_slot_memory_package.sh --loans-only IMAGE GUARDS OUT'
    echo '       link_slot_memory_package.sh --compressors-only IMAGE CORE DIRECT OUT'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd -- "$1" && pwd -P)
mode='' progress='' released='' complete=false
n=$#
while [ "$n" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --loans-only|--compressors-only|--summary-only) [ -z "$mode" ] || bad; mode=$1 ;;
        --require-complete) complete=true ;;
        --progress|--release|--progress=*|--release=*)
            key=$1
            case "$1" in
                *=*) arg=${1#*=} ;;
                *) [ "$n" -gt 1 ] || bad; shift; n=$((n-1)); arg=$1 ;;
            esac
            [ -n "$arg" ] || bad
            case "$key" in
                --progress*) progress=$arg ;;
                *) released=$arg ;;
            esac ;;
        -*) bad ;;
        *) set -- "$@" "$1" ;;
    esac
    shift
    n=$((n-1))
done
case "$mode" in
    --loans-only|--compressors-only)
        [ -z "$released$progress" ] && [ "$complete" = false ] || bad ;;
esac
case "$mode" in
    --loans-only) [ "$#" = 3 ] || bad; guards=$(absolute "$2");out=$3 ;;
    --compressors-only) [ "$#" = 4 ] || bad; direct=$(absolute "$3");out=$4 ;;
    *) [ "$#" = 4 ] || bad; guards=$(absolute "$3");out=$4 ;;
esac
if [ -n "$progress" ]; then progress=$(absolute "$progress"); fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "$(dirname "$out")/.link-slot.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "$released" ]; then
    released=$(realpath "$released")
    cp "$released" "$work/release-report"
    parent=$(absolute "$(dirname "$released")")
fi
cp "$1" "$work/image"
if [ "$mode" != --loans-only ]; then cp "$2" "$work/core"; fi
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
slots=${MAKOTO_SLOT_PACKAGE:-$(literal_build release/slot_package)}
cd "$work"
ln -s "$release" release
ln -s "$out" out
compile() {
    sh "$release/guard_observer/compile.sh" "$out/$1.lean" "$out" "$deps"
}
publish() {
    sed '1d' receipt >checked
    mv checked "out/$1"
    if [ "$complete" = true ] && ! "$slots" complete >/dev/null; then
        echo 'saved return slot proof has uncovered stores or ABI loans' >&2
        exit 1
    fi
    head -n1 receipt
}
if [ "$mode" != --compressors-only ]; then
    if [ ! -f "$guards/bodies/package-guards.json" ]; then
        ln -s "$guards" archive
        generation=$("$slots" archive)
        guards=$guards/$generation
    fi
    ln -s "$guards" guards
fi
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
if [ "$mode" = --loans-only ]; then
    "$reader" index image >index
    inventory=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
    "$slots" loans >observations
    "$inventory" loans observations >generated
    jq -erj '.source' generated >out/SavedLinkBodyLoans.lean
    deps="$out:$guards/bodies:$guards/update:$guards/text/domains:$guards/text/object:$formal/.lake/build/lib/lean"
    compile SavedLinkBodyLoans
    "$slots" loans-result >receipt
    publish link-slot-loans.json
    exit 0
fi

"$reader" ranges image core >ranges
if [ "$mode" != --compressors-only ]; then
    machine=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
    jq -cj '[.fns[].name]' core >names
    "$machine" symbol names >cache
    jq -nc --rawfile c cache '[$c,"_mk_crc64_xz_copy"]' >requests
    "$reader" code image requests >symbols
    if [ -z "$mode" ]; then
        export MAKOTO_SLOT_PACKAGE=$slots MAKOTO_IMAGE_READER=$reader MAKOTO_LITERAL_MACHINE=$machine
        driver=$release/link_slot_memory_package.sh
        direct=$out/direct-qualified
        arguments=$out/arguments-complete
        registers() {
            # shellcheck source=formal/native/release/slot_stack/prepare.sh
            . "$release/slot_stack/prepare.sh"
            stack_prepare
            sh "$release/link_slot_memory.sh" image "$direct" >/dev/null
            sh "$release/crc64_memory.sh" image "$direct" "$out/crc-copy"
            sh "$driver" --compressors-only image core "$direct" "$out/compressor-physical" >/dev/null
            sh "$release/link_slot_memory.sh" --tag-slots core "$direct" image "$out/tags" >/dev/null
            sh "$release/prefix_slots.sh" image core "$direct" "$out/prefixes" >/dev/null
            sh "$release/link_slot_memory.sh" --arguments core "$direct" image "$arguments" >/dev/null
            sh "$release/link_slot_memory.sh" --calls core "$direct" "$arguments" image "$out/calls-complete" >/dev/null
            sh "$release/link_slot_memory.sh" --aliases "$direct" "$arguments" image "$out/aliases-complete" >/dev/null
        }
        symbolic() {
            sh "$release/link_slot_memory_header.sh" image core "$out/header"
            sh "$release/link_slot_memory_header.sh" --result image core "$out/header-result-complete"
            sh "$release/copy_progress.sh" --slots --image image --core core --out "$out/copies"
            sh "$release/link_slot_memory_header.sh" --frame image core "$out/frame-writer"
            sh "$release/literal_format_progress.sh" --slots image core "$out/literal"
            sh "$release/array_read_progress.sh" --slots --image image --core core --out "$out/arrays"
        }
        registers &
        reg=$!
        symbolic >/dev/null &
        sym=$!
        sh "$driver" --loans-only image "$guards" "$out/loans" >/dev/null &
        loans=$!
        status=0
        for job in "$reg" "$sym" "$loans"; do wait "$job" || status=$?; done
        [ "$status" = 0 ] || exit "$status"
        sh "$release/scalar_progress.sh" --slots --physical "$direct" "$work/image" "$work/core" "$out/scalar-writers" >/dev/null
    fi

    # --summary-only reads existing receipts. It never substitutes a
    # summary for the independent Lean replays in a full qualification.
    bind=false
    linked=false
    if [ -n "$released" ]; then
        generation=$("$slots" release-directory)
        ln -s "$parent/$generation" verified
        bind=true
    fi
    if [ -n "$progress" ]; then
        sh "$release/return_sites.sh" loans "$out" "$progress" "$guards" >/dev/null
        linked=true
    fi
    printf '{"release":%s,"progress":%s}\n' "$bind" "$linked" >flags
    "$slots" summary >receipt
    publish link-slot-isolation.json
    exit 0
fi

marks=${MAKOTO_LINK_MARKS:-$(literal_build release/link_marks)}
deps=$out:$direct
src=release/link_marks
"$slots" compressor-jobs >"jobs"
jq -er '.[]|join(" ")' release/slot_package/models.json >models
while read -r module file; do
    cp "release/$file" "out/$module.lean"
    compile "$module"
done <models

# Each checkpoint depends on the base. The final theorem requires the
# whole ordered sequence and both mutation checks must replay together.
while read -r width skip size data; do
    printf '%s' "$data" >"metadata-$width"
    dd if=image of="code-$width" bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
    decoder=DecodeCompressor$width
    "$marks" --sha-lean "code-$width" "$src/ShaDecode.lean.inc" >"out/$decoder.lean"
    (cd "$formal"; LEAN_PATH="$deps" lean -j1 -DwarningAsError=true --run "$out/$decoder.lean") >decoded
    "$marks" --sha-cut "code-$width" "metadata-$width" decoded "$src/ShaProgram.lean.inc" \
        "$src/ShaPart.lean.inc" "$src/ShaProof.lean.inc" "$src/ShaMutation.lean.inc" \
        "$src/ShaStore.json.in" >packet
    count=$("$slots" parts)
    theorem=ShaSlot$width
    jq -erj '.[1]' packet >"out/${theorem}Base.lean"
    compile "${theorem}Base"
    i=0
    first=''
    while [ "$i" -lt "$count" ]; do
        part=${theorem}Part$i
        jq -erj ".[2][$i][1]" packet >"out/$part.lean"
        if [ -z "$first" ]; then
            compile "$part" </dev/null &
            first=$!
        else
            compile "$part" || { wait "$first";exit 1; }
            wait "$first"
            first=''
        fi
        i=$((i+1))
    done
    if [ -n "$first" ]; then wait "$first"; fi
    jq -erj '.[4]' packet >"out/$theorem.lean"
    compile "$theorem"
    jq -erj '.[5]' packet >"control-$width"
    mv packet "packet-$width"
done <"jobs"
"$marks" --sha-cell control-32 control-64 "$src/ShaCells.lean.inc" >out/ShaMutationBytes.lean
compile ShaMutationBytes
"$slots" compressor-result >receipt
publish link-slot-sha.json
