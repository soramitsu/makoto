#!/bin/sh
# Replay the linked instruction proof or connect its exact bytes to the
# signed source. Only publish a receipt after checking every Lean object.
set -eu
export LC_ALL=C
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: streaming_range_contract.sh --range-only --image IMAGE --core CORE --out DIR'
    echo '       streaming_range_contract.sh --image IMAGE --core CORE --defs FILE --native DIR --out DIR'
}
bad() { usage >&2; exit 2; }
image='' core='' definitions='' archive='' out='' direct=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --range-only) direct=yes; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) [ "$#" -ge 2 ] || bad; key=$1; shift; value=$1 ;;
        *) bad ;;
    esac
    case "$key" in
        --image) image=$value ;;
        --core) core=$value ;;
        --defs) definitions=$value ;;
        --native) archive=$value ;;
        --out) out=$value ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
if [ "$direct" = yes ]; then
    [ -z "$definitions" ] && [ -z "$archive" ] || bad
else
    [ -n "$definitions" ] && [ -n "$archive" ] || bad
fi
mkdir -p "$out"
out=$(CDPATH='' cd "$out" && pwd -P)
work=$(mktemp -d "$out/.checking.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
checks=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
range=${MAKOTO_STREAMING_CRC:-$(literal_build release/streaming_crc)}
stage=$work/modules
mkdir -p "$stage"

# Keep the checked ranges, ABI name and actual image bytes together.
resolve_range() {
    cp "$image" "$work/image"
    cp "$core" "$work/core"
    "$reader" index "$work/image" > "$work/index"
    "$reader" ranges "$work/image" "$work/core" > "$work/ranges"
    "$checks" range-entry "$work/core" > "$work/fid"
    "$range" --select "$work/index" "$work/ranges" "$work/core" "$work/fid" "$work/image" > "$work/selection"
    head -n 1 "$work/selection" > "$work/layout"
    sed -n '2{p;q;}' "$work/selection" > "$work/line"
    head -c "$(($(wc -c < "$work/line")-1))" "$work/line" > "$work/routine"
    tail -c 136 "$work/selection" > "$work/code"
    "$range" "$work/layout" "$work/code" "$work/image" "$work/routine" \
        "$release/streaming_range.lean.inc" "$release/streaming_range_loop.lean.inc" \
        "$release/streaming_range_entry.lean.inc" "$release/streaming_crc/Range.lean.inc" \
        "$release/streaming_crc/Report.json.in" > "$work/pair"
    jq -erj '.[0]' "$work/pair" > "$work/generated"
    jq -c '.[1]' "$work/pair" > "$work/receipt"
}

certify() {
    "$range" --certify "$work/layout" "$work/code" "$work/image" "$work/routine" \
        "$1" "$work/receipt" > "$work/checked"
    sed '1d' "$work/checked" > "$work/expected"
}

compile_one() (
    name=$1
    file=$2
    shift 2
    cd "$formal"
    export LEAN_PATH="$stage:$formal/.lake/build/lib/lean"
    if [ "$direct" = yes ]; then
        log=$stage/StreamingRange-axioms.log
        lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/$file.olean" "$stage/$file.lean" > "$log" ||
            { cat "$log" >&2; exit 1; }
        if grep -E 'sorryAx|Lean.ofReduceBool' "$log" >&2; then
            echo 'unexpected native/sorry axiom' >&2
            exit 1
        fi
    else
        lean -DwarningAsError=true "$@" -R "$stage" -o "$stage/$file.olean" "$stage/$file.lean" \
            >> "$stage/source-bridge.log" 2>&1 || { cat "$stage/source-bridge.log" >&2; exit 1; }
    fi
    leanchecker "$name"
)

bridge_inputs() {
    resolve_range
    certify "$work/generated"
    "$range" --inputs "$work/core" "$definitions" "$work/expected" "$archive/streaming-range.json" > "$work/inputs"
    "$checks" range-source "$work/inputs" "$work/generated" "$archive/StreamingRange.lean"
}

if [ "$direct" = yes ]; then
    resolve_range
    cp "$work/generated" "$stage/StreamingRange.lean"
    compile_one StreamingRange StreamingRange
    certify "$stage/StreamingRange.lean"
    cmp "$work/generated" "$stage/StreamingRange.lean"
    mv "$stage"/* "$out/"
    mv "$work/expected" "$out/streaming-range.json"
    head -n 1 "$work/checked"
    exit 0
fi

bridge_inputs > "$work/before"
mkdir -p "$stage/MakotoPkg" "$stage/audit/Norito"
cp "$definitions" "$stage/MakotoPkg/Defs.lean"
cp "$formal/audit/Norito/Crc64Contract.lean" "$stage/audit/Norito/Crc64Contract.lean"
cp "$archive/StreamingRange.lean" "$stage/StreamingRange.lean"
cp "$release/streaming_range_contract.lean.inc" "$stage/StreamingContract.lean"
cmp "$stage/StreamingRange.lean" "$work/generated"
compile_one MakotoPkg.Defs MakotoPkg/Defs -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096
compile_one audit.Norito.Crc64Contract audit/Norito/Crc64Contract
compile_one StreamingRange StreamingRange
compile_one StreamingContract StreamingContract

# A changed image, definition set, source or receipt reopens the bridge.
bridge_inputs > "$work/after"
cmp "$work/before" "$work/after"
cmp "$definitions" "$stage/MakotoPkg/Defs.lean"
cmp "$stage/StreamingRange.lean" "$work/generated"
"$range" --complete "$work/after" "$stage/StreamingContract.lean" "$stage/audit/Norito/Crc64Contract.lean" \
    "$stage/MakotoPkg/Defs.olean" "$stage/audit/Norito/Crc64Contract.olean" "$stage/StreamingRange.olean" \
    "$stage/StreamingContract.olean" > "$work/report"
mkdir -p "$out/MakotoPkg" "$out/audit/Norito"
mv "$stage/MakotoPkg"/* "$out/MakotoPkg/"
mv "$stage/audit/Norito"/* "$out/audit/Norito/"
mv "$stage"/*.lean "$stage"/*.olean "$stage/source-bridge.log" "$out/"
mv "$work/report" "$out/source-bridge.json"
jq -er .theorem "$out/source-bridge.json"
