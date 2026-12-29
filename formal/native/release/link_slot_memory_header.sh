#!/bin/sh
# Files and proof processes for the Makoto frame observer, projection and
# receipt reader. Only use instructions re-extracted from this image.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd -- "$here/.." && pwd -P)
usage() { echo 'usage: link_slot_memory_header.sh [--frame | --result | --streaming BOUNDS | --progress CONTROL] IMAGE CORE OUT'; }
invalid() { usage >&2; exit 2; }
mode=slots image='' core='' out='' ranks=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --frame|--result|--streaming|--progress|--streaming=*|--progress=*)
            [ "$mode" = slots ] || invalid
            arg=$1
            case "$arg" in
                --frame) mode=frame ;;
                --result) mode=result ;;
                *)
                    case "$arg" in --streaming*) mode=streaming ;; *) mode=progress ;; esac
                    case "$arg" in
                        *=*) ranks=${arg#*=} ;;
                        *) [ "$#" -gt 1 ] || invalid; shift; ranks=$1 ;;
                    esac
                    [ -n "$ranks" ] || invalid ;;
            esac ;;
        -*) invalid ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           elif [ -z "$out" ]; then out=$1
           else invalid
           fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/header-evidence.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$here/literal_tools.sh"
mkdir -p "$out"
out=$(CDPATH='' cd "$out" && pwd -P)
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
machine=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
renderer=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
projection=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
receipts=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
pkg=$here/term_projection
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
if [ -n "$ranks" ]; then
    ranks=$(CDPATH='' cd "$ranks" && pwd -P)
    "$receipts" ranks "$work/image" "$ranks/bounds.json" "$ranks/Transitive.lean" > "$work/ranks"
fi
case "$mode" in
    streaming|result) plan=bounded; entry=inspect_header_bounded; echo '[]' > "$work/links" ;;
    frame)
        plan=writer; entry=write_frame
        echo '["_mk_crc64_xz_copy"]' > "$work/keys"
        "$reader" code "$work/image" "$work/keys" > "$work/links" ;;
    *) plan=header; entry=write_header
       "$reader" linkage "$work/image" > "$work/links" ;;
esac
"$tables" select "$work/core" "$native/frame_trace/$plan.json" \
    "$work/ranges" "$work/image" > "$work/selection"

observe() {
    "$machine" "$entry" "$work/selection" "$work/links" "$@"
}
publish() {
    "$machine" manifest "$work/report" > "$work/formatted"
    staging=$(mktemp "$out/.$1.XXXXXXXX")
    cp "$work/formatted" "$staging"
    mv "$staging" "$out/$1"
}
project() {
    jq -ec --rawfile template "$pkg/header_$1.lean.inc" --rawfile model "$pkg/header.lean.inc" \
        --rawfile any_order "$pkg/any_order.lean.inc" \
        '.+{template:$template,model:$model,any_order:$any_order}' "$2" > "$work/request"
    "$projection" "header-$1" "$work/request"
}
verify() (
    folder=$1 module=$2 theorem=$3
    mkdir -p "$folder"
    printf '{"module":"%s","theorem":"%s"}\n' "$module" "$theorem" > "$work/obligation"
    "$renderer" "$4" "$work/obligation" "$work/theorem" "$native/core_axioms.lean.inc" > "$work/module"
    case "$(head -n 1 "$work/module")" in
        distance) literal_audit "$folder" SliceDistance ;;
        plain) ;;
        *) exit 1 ;;
    esac
    sed '1d' "$work/module" > "$folder/$module.lean"
    literal_lean "$folder" "$module" ''
)
receipt() {
    "$receipts" "$mode" "$work/image" "$work/core" "$work/inventory" "$@" > "$work/report"
}
if [ "$mode" = frame ]; then
    observe frame-windows > "$work/frame"
    project frame "$work/frame" > "$work/projected"
    jq -erj '.[0]' "$work/projected" > "$work/theorem"
    jq -ec '.[1]' "$work/projected" > "$work/inventory"
    literal_audit "$out" SliceDistance >&2
    verify "$out" FrameWriterSlotCandidate FrameWriterSlot.checked scoped >&2
    receipt "$out/FrameWriterSlotCandidate.lean" "$out/refutation.lrat"
    publish link-slot-frame-writer.json
    jq -er '[.reachable_words,.symbolic_paths,(.indirect_store_pcs|length)]|join(" ")' "$work/report"
elif [ "$mode" = result ]; then
    observe bounded-result > "$work/result"
    jq -ec --slurpfile selected "$work/selection" '
        $selected[0].entries["frame::inspect_header_bounded"] as $e |
        {bounded:true,start:$e.base,length:($e.code|length),static:.indirect,
         visits:[.seen[]|$e.base+4*.],writes}' "$work/result" > "$work/stores"
    "$projection" header-stores "$work/stores" > "$work/inventory"
    project result "$work/result" > "$work/theorem"
    verify "$out" BoundedHeaderSlotCandidate BoundedHeaderSlot.checked scoped >&2
    receipt "$work/selection" "$work/result" "$out/BoundedHeaderSlotCandidate.lean" "$out/refutation.lrat"
    publish link-slot-header-result.json
    jq -er '[.instructions,.symbolic_paths,(.indirect_store_pcs|length)]|join(" ")' "$work/report"
elif [ "$mode" = streaming ]; then
    paths=${MAKOTO_FRAME_PATHS:-$(literal_build release/frame_paths)}
    observe bounded > "$work/trace"
    jq -ec --slurpfile selected "$work/selection" --slurpfile bounds "$work/ranks" '
        $selected[0] as $s | .entries=[$s.ids|to_entries|sort_by(.value)[] |
        [(.key|ltrimstr("frame::")),.value,$s.entries[.key].base,$bounds[0].ranks[.key]]]' \
        "$work/trace" > "$work/linked"
    for name in inspect_header_bounded inspect_header read_word; do
        "$receipts" body "$work/selection" "$name" > "$work/$name"
    done
    "$paths" bounded "$work/linked" "$work/inspect_header_bounded" "$work/inspect_header" \
        "$work/read_word" "$here/streaming_header.lean.inc" "$here/frame_paths/Bounded.lean.inc" \
        "$here/frame_paths/Finishes.lean.inc" "$here/frame_paths/Refines.lean.inc" > "$work/bounded"
    jq -erj '.[0]' "$work/bounded" > "$work/theorem"
    jq -erj '.[1]' "$work/bounded" > "$out/StreamingHeader.lean"
    jq -ec '.[2]' "$work/bounded" > "$work/inventory"
    sat=$out/refinement
    verify "$sat" StreamHeaderFields streamedHeaderRefines theorem >&2
    (
        cd "$formal"
        export LEAN_PATH="$out:$ranks"
        lean -DwarningAsError=true -R "$out" -o "$out/StreamingHeader.olean" "$out/StreamingHeader.lean"
        leanchecker StreamingHeader
    ) >&2
    receipt "$work/selection" "$work/trace" "$out/StreamingHeader.lean" \
        "$sat/StreamHeaderFields.lean" "$sat/problem.cnf" "$sat/refutation.lrat"
    publish streaming-header.json
    "$machine" report "$work/report"
elif [ "$mode" = slots ]; then
    for label in Plain Padded; do
        shape=plain; if [ "$label" = Padded ]; then shape=padded; fi
        observe header-slots "$shape" > "$work/raw"
        jq -ec '.reached=(.visits|unique)|.stack|=unique' "$work/raw" > "$work/$label"
        project slots "$work/$label" > "$work/theorem"
        verify "$out/$label" "HeaderSlot${label}Candidate" "HeaderSlot$label.checked" scoped >&2
    done
    jq -enc --slurpfile selected "$work/selection" --slurpfile a "$work/Plain" --slurpfile b "$work/Padded" '
        $selected[0].entries["frame::write_header"] as $e |
        {bounded:false,start:$e.base,length:($e.code|length),static:$a[0].indirect,
         visits:(($a[0].reached+$b[0].reached)|unique),
         writes:([($a[0].public+$b[0].public)[]|select(.[1]=="store")|.[0]]|unique)}' > "$work/stores"
    "$projection" header-stores "$work/stores" > "$work/inventory"
    receipt "$work/Plain" "$work/Padded" "$out/Plain/HeaderSlotPlainCandidate.lean" \
        "$out/Plain/refutation.lrat" "$out/Padded/HeaderSlotPaddedCandidate.lean" "$out/Padded/refutation.lrat"
    publish link-slot-header.json
    jq -er '[.indirect_store_pcs,.reached_indirect_stores,.unreachable_on_source_domain]|map(length)|join(" ")' "$work/report"
else
    for label in Plain Padded; do
        shape=plain; if [ "$label" = Padded ]; then shape=padded; fi
        observe header-guards "$shape" > "$work/raw"
        project guards "$work/raw" > "$work/guards"
        jq -erj '.[0]' "$work/guards" > "$work/theorem"
        verify "$out/$label" "HeaderGuards$label" "HeaderGuards$label.guards" scoped >&2
        jq -ec --slurpfile proof "$work/guards" \
            '{padded,visits,word_sites,binders:$proof[0][1],arguments:$proof[0][2]}' "$work/raw" > "$work/$label"
    done
    jq -ec --slurpfile bounds "$work/ranks" --slurpfile a "$work/Plain" --slurpfile b "$work/Padded" \
        --slurpfile links "$work/links" --rawfile entry "$pkg/header_entry.lean.inc" \
        --rawfile template "$pkg/header_progress.lean.inc" --rawfile model "$here/header_progress.lean.inc" '
        .entries["frame::write_header"] as $e |
        {start:$e.base,code:$e.code,callee:.entries["frame::write_word"].base,
         bzero:($links[0].imports[]|select(.[1]=="_bzero")|.[0]),
         paths:[$a[0],$b[0]],bound:$bounds[0].ranks["frame::write_word"],
         template:$template,entry:($entry|sub("\\n+$";"")),model:$model}' "$work/selection" > "$work/request"
    "$projection" header-progress "$work/request" > "$work/compiled"
    jq -erj '.[0]' "$work/compiled" > "$out/HeaderProgress.lean"
    jq -ec '.[1]' "$work/compiled" > "$work/inventory"
    (
        cd "$formal"
        export LEAN_PATH="$out:$ranks:$out/Plain:$out/Padded"
        log=$out/HeaderProgress-axioms.log
        lean -j1 -DwarningAsError=true -R "$out" -o "$out/HeaderProgress.olean" "$out/HeaderProgress.lean" > "$log" || { cat "$log"; exit 1; }
        if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$log"; then cat "$log"; exit 1; fi
        leanchecker HeaderProgress
    ) >&2
    receipt "$out/HeaderProgress.lean" "$out/Plain/HeaderGuardsPlain.lean" \
        "$out/Plain/problem.cnf" "$out/Plain/refutation.lrat" "$out/Padded/HeaderGuardsPadded.lean" \
        "$out/Padded/problem.cnf" "$out/Padded/refutation.lrat"
    publish header-progress.json
    jq -ec '.entries' "$work/report"
fi
