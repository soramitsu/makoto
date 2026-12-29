#!/bin/sh
# Run the native frame observers and replay the selected Lean modules.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: frame_seal_progress.sh [--entry seal_frame|write_frame|open_frame|fixtures|encoder|domains|public] [--replay PATH] [--frame-proof DIR] [--replay-arguments DIR] IMAGE CORE OUT [HEADER] [CONTROL CRC]'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd "$1" && pwd -P)
mode=seal_frame parent='' previous='' replay='' n=0
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) [ "$#" -ge 2 ] || bad; key=$1; shift; value=$1 ;;
        -*) bad ;;
        *)
            n=$((n+1))
            case "$n" in
                1) image=$1 ;;
                2) core=$1 ;;
                3) out=$1 ;;
                4) fourth=$1 ;;
                5) fifth=$1 ;;
                6) sixth=$1 ;;
                *) bad ;;
            esac
            shift
            continue
            ;;
    esac
    case "$key" in
        --entry) mode=$value ;;
        --frame-proof) parent=$value ;;
        --replay) previous=$value ;;
        --replay-arguments) replay=$value ;;
        *) bad ;;
    esac
    shift
done
case "$mode" in
    public|domains)
        [ "$n" = 3 ] && [ -z "$parent$replay" ] || bad
        if [ "$mode" = public ] && [ -n "$previous" ]; then previous=$(absolute "$previous"); fi ;;
    open_frame)
        [ "$n" = 5 ] && [ -z "$parent$previous" ] || bad
        control=$(absolute "$fourth")
        crc=$(absolute "$fifth") ;;
    seal_frame|write_frame|fixtures|encoder)
        [ "$n" = 6 ] && [ -z "$previous" ] || bad
        if [ "$mode" = fixtures ] || [ "$mode" = encoder ]; then
            [ -n "$parent" ] && [ -z "$replay" ] || bad
            parent=$(absolute "$parent")
        else
            [ -z "$parent" ] || bad
        fi
        header=$(absolute "$fourth")
        control=$(absolute "$fifth")
        crc=$(absolute "$sixth") ;;
    *) bad ;;
esac
if [ -n "$replay" ]; then replay=$(absolute "$replay"); fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "$(dirname "$out")/.frame.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
driver=${MAKOTO_FRAME_PROGRESS:-$(literal_build release/frame_progress)}
if [ "$mode" != open_frame ]; then paths=${MAKOTO_FRAME_PATHS:-$(literal_build release/frame_paths)}; fi
pkg=$release/frame_paths
cp "$image" "$work/image"
cp "$core" "$work/core"
if [ "$mode" = domains ] && [ -n "$previous" ]; then cp "$previous" "$work/previous"; fi
cd "$work"
ln -s "$out" out
if [ -n "${control:-}" ]; then ln -s "$control" control; ln -s "$crc" crc; fi
if [ -n "${header:-}" ]; then ln -s "$header" header; fi
if [ -n "$parent" ]; then ln -s "$parent" parent; fi

"$reader" index image >index
"$reader" ranges image core >ranges
"$reader" linkage image >links
"$audit" facts index ranges links core image >view
echo '["_mk_crc64_xz_copy"]' >names
"$reader" code image names >helper

# The independent checker gets the file that was supplied to Lean.
# Save axiom logs only for the modules whose existing contract requires them.
compile() (
    job=$1
    export LEAN_PATH=$2
    cd "$formal"
    file="$out/$job"
    lean -j1 -DwarningAsError=true -R "$out" -o "$file.olean" "$file.lean" > "$file-axioms.log" ||
        { cat "$file-axioms.log" >&2; exit 1; }
    if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$file-axioms.log"; then
        echo "unexpected native/sorry axiom" >&2
        exit 1
    else
        [ "$?" -eq 1 ] || exit 1
    fi
    leanchecker "$job"
)
unpack() {
    head -n 1 packet >rows
    tail -c "+$((1+$(wc -c <rows)))" packet >code
}
select_frame() {
    "$tables" select core "$native/frame_trace/$1.json" ranges image >selection
}
publish() {
    "$driver" "$1" >checked
    mv checked "$out/$2"
}
case "$mode" in
    domains|fixtures)
        closed=${MAKOTO_FRAME_CLOSED:-$(literal_build frame_closed)}
        "$closed" observe image core index ranges helper >traces ;;
    *)
        tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
        if [ "$mode" != encoder ]; then machine=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}; fi ;;
esac

case "$mode" in
    domains)
        "$driver" domains >packet
        unpack
        "$paths" domains rows code "$pkg/Loans.lean.inc" "$pkg/Slot.lean.inc" >rendered
        jq -erj '.[0]' rendered >out/ClosedFrameLoans.lean
        literal_lean "$out" ClosedFrameLoans plain
        check=domains-result
        if [ -n "$previous" ]; then check=domains-replay; fi
        publish "$check" fixture-domains.json
        jq -er '"Verified private frame call domains: \(.sites|length)"' out/fixture-domains.json ;;
    public)
        select_frame header
        "$machine" write_header selection links handoff >write_header.dom
        rule=$("$driver" reader)
        if [ "$rule" = stream ]; then
            inspect=inspect_header_bounded
            select_frame bounded
            echo '[]' >none
            "$machine" "$inspect" selection none handoff >"$inspect.dom"
        else
            inspect=inspect_header
            select_frame reader
            "$machine" "$inspect" selection helper handoff >"$inspect.dom"
        fi
        select_frame "$rule"
        "$machine" open_frame selection helper handoff >open_frame.dom
        select_frame writer
        for name in seal_frame write_frame; do
            "$machine" "$name" selection helper handoff >"$name.dom"
        done
        "$driver" public >packet
        unpack
        jq -acj '.claims' rows >claims
        "$paths" handoff rows code claims "$pkg/Forwarded.lean.inc" "$release/streaming_header.lean.inc" \
            "$pkg/Calls.lean.inc" "$native/core_axioms.lean.inc" >rendered
        if [ "$rule" = stream ]; then
            folder=$out/default-header
            mkdir -p "$folder"
            cp "$native/Flow.lean" "$folder/Flow.lean"
            literal_lean "$folder" Flow plain
            jq -erj '.[0]' rendered >"$folder/ForwardedHeader.lean"
            literal_lean "$folder" ForwardedHeader plain
        fi
        i=0
        for group in write_header/plain write_header/padded "$inspect/calls" seal_frame/calls open_frame/calls write_frame/calls; do
            folder=$out/$group
            mkdir -p "$folder"
            case "$group" in
                open_frame/calls) literal_audit "$folder" FramePadding ;;
                write_frame/calls) literal_audit "$folder" SliceDistance ;;
            esac
            jq -erj ".[1][$i]" rendered >"$folder/FrameCalls.lean"
            literal_lean "$folder" FrameCalls "${previous:+$previous/$group}"
            i=$((i+1))
        done
        publish public-result domains.json
        jq -er '"Verified public frame call domains: \(.sites|length)"' out/domains.json ;;
    open_frame)
        parse=${MAKOTO_PARSE_PATHS:-$(literal_build release/parse_paths)}
        rule=$("$driver" reader)
        select_frame "$rule"
        "$machine" open_frame selection helper open-loans >open_frame
        "$driver" open_frame >packet
        unpack
        "$audit" edges rows code >edges
        "$driver" scan >scan
        jq -erj '.[5]' open_frame >loans
        model=$release/parse_paths
        "$parse" scan code loans "$native/core_axioms.lean.inc" "$model/FrameArguments.lean.inc" \
            "$release/scan_bytes.lean.inc" "$release/frame_open_progress.lean.inc" "$model/Frame.lean.inc" >rendered
        mkdir -p out/arguments
        jq -erj '.[0]' rendered >out/arguments/OpenReaderLoans.lean
        literal_lean "$out/arguments" OpenReaderLoans "$replay"
        jq -erj '.[1]' rendered >out/OpenFrame.lean
        compile OpenFrame "$out:$out/arguments:$control:$crc"
        publish open-result frame-open-progress.json
        jq -er '.entry' out/frame-open-progress.json ;;
    seal_frame|write_frame)
        select_frame writer
        "$machine" "$mode" selection helper writer-progress >"$mode"
        "$driver" "$mode" >packet
        unpack
        for label in Plain Padded; do literal_rup "$header/$label"; done
        "$paths" writers rows code "$pkg/Partition.lean.inc" "$pkg/NativeWriter.lean.inc" \
            "$pkg/Done.lean.inc" "$pkg/ApplyHeader.lean.inc" "$native/core_axioms.lean.inc" \
            "$release/frame_seal_progress.lean.inc" >rendered
        mkdir -p out/arguments
        if [ "$mode" = write_frame ]; then
            literal_audit "$out/arguments" SliceDistance
            tag=write pair=Write
        else
            tag=seal pair=Seal
        fi
        deps="$out:$header:$header/Plain:$header/Padded:$control:$crc"
        jq -erj '.[0]' rendered >"out/arguments/${pair}Paths.lean"
        literal_lean "$out/arguments" "${pair}Paths" "$replay" "$deps"
        jq -erj '.[1]' rendered >"out/${pair}Frame.lean"
        compile "${pair}Frame" "$deps:$out/arguments"
        publish "$tag-result" "frame-$tag-progress.json"
        jq -er '.entry' "out/frame-$tag-progress.json" ;;
    fixtures|encoder)
        deps="$out:$parent:$parent/arguments:$header:$header/Plain:$header/Padded:$control:$crc"
        if [ "$mode" = fixtures ]; then
            "$driver" fixtures >fixture-ids
            while read -r i; do
                echo "$i" >id
                "$driver" fixture >packet
                unpack
                "$paths" fixture rows code "$pkg/Fixture.lean.inc" "$pkg/Helper.lean.inc" \
                    "$pkg/Scalar.lean.inc" "$pkg/Header.lean.inc" "$pkg/Writer.lean.inc" >"fixture-$i"
                jq -erj '.[0]' "fixture-$i" >"out/FrameFixture$i.lean"
                compile "FrameFixture$i" "$deps"
            done < fixture-ids
            "$driver" fixtures-result >receipt
            sed '1d' receipt >checked
            mv checked out/frame-fixture-progress.json
            head -n1 receipt
        else
            buffers=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
            calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
            "$tables" select core "$native/checked_buffers/fields.json" >types
            "$buffers" bind-fields types >bindings
            "$driver" encoder >packet
            unpack
            "$calls" rows rows >visited
            "$driver" encoder-data >args
            "$paths" encoder args code "$pkg/Encoder.lean.inc" "$release/encoder_seal_machine.lean.inc" \
                "$release/encoder_seal_progress.lean.inc" >rendered
            jq -erj '.[0]' rendered >out/EncoderSeal.lean
            compile EncoderSeal "$deps"
            publish encoder-result encoder-seal-progress.json
            jq -er '.entry' out/encoder-seal-progress.json
        fi ;;
esac
