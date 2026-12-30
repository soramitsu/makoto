#!/bin/sh
# Replay both slice observers and the optimized Text assignment on one release.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: copy_progress.sh --image IMAGE --core CORE --out DIR [--slots | --assign UTF8 CONTROL [--vector DIR] [--scalar DIR]]'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd -- "$1" && pwd -P)
image='' core='' out='' mode=progress vector='' scalar=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --slots) [ "$mode" = progress ] || bad; mode=slots ;;
        --assign)
            [ "$mode" = progress ] && [ "$#" -ge 3 ] && [ -n "$2" ] && [ -n "$3" ] || bad
            mode=assign; utf8=$2; control=$3; shift 2 ;;
        --image|--core|--out|--vector|--scalar|--image=*|--core=*|--out=*|--vector=*|--scalar=*)
            key=$1
            case "$key" in
                *=*) value=${key#*=} ;;
                *) [ "$#" -gt 1 ] || bad; shift; value=$1 ;;
            esac
            [ -n "$value" ] || bad
            case "$key" in
                --image*) image=$value ;;
                --core*) core=$value ;;
                --out*) out=$value ;;
                --vector*) vector=$value ;;
                --scalar*) scalar=$value ;;
            esac ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
if [ "$mode" = assign ]; then
    utf8=$(absolute "$utf8")
    vector=$(absolute "${vector:-$utf8/vector}")
    scalar=$(absolute "${scalar:-$utf8/scalar}")
    control=$(absolute "$control")
elif [ -n "$vector$scalar" ]; then bad
fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "${TMPDIR:-/tmp}/copy-progress.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(absolute "$work")
cp "$image" "$work/image"
cp "$core" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
entries=${MAKOTO_COPY_ENTRIES:-$(literal_build release/copy_entries)}
paths=${MAKOTO_COPY_PATHS:-$(literal_build release/copy_paths)}
src=$release/copy_paths
check=$release/guard_observer/compile.sh
lib=$formal/.lake/build/lib/lean
cd "$work"
ln -s "$out" out
printf '%s' "$mode" >kind
"$reader" ranges image core >ranges
"$reader" linkage image >links
if [ "$mode" != progress ]; then
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    object=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
    "$tables" select core "$native/text_object/core.json" ranges image >selected
    "$object" bind selected >size
    "$entries" assignment >input
    "$object" release input >observed
    jq -e . observed >/dev/null
    "$entries" assign >assign
fi

copy_observer() (
    export MAKOTO_IMAGE_READER=$reader MAKOTO_TEXT_COPY=$copy
    folder=$1
    shift
    sh "$native/text_copy.sh" --image image --core core --output "$out/$folder" "$@" >"$folder.header"
    "$entries" "$folder" >"$folder"
    "$entries" "$folder-metadata" >meta
    for path in zero positive; do "$copy" "$path" meta "$folder" >"$folder.$path"; done
)

compile() {
    jq -erj ".[$1]" packet >"$2/$3.lean"
    sh "$check" "$2/$3.lean" "$2" "$4"
}

if [ "$mode" = assign ]; then
    ln -s "$utf8" utf8
    ln -s "$vector" vector
    ln -s "$scalar" scalar
    ln -s "$control" control
    "$entries" bound >claims
    "$paths" assign claims assign "$release/text_assign_progress.lean.inc" "$src/assignment_audit.lean.inc" >packet
    compile 0 "$out" TextAssign "$out:$utf8:$vector:$scalar:$control"
    file=text-assign-progress
    lines=2
else
    copy=${MAKOTO_TEXT_COPY:-$(literal_build text_copy)}
    copy_observer payload --payload
    copy_observer text
    if [ "$mode" = progress ]; then
        cp "$native/Flow.lean" out/Flow.lean
        cp "$release/ControlBounds.lean.inc" out/ControlBounds.lean
        for name in Flow ControlBounds; do sh "$check" "$out/$name.lean" "$out"; done
        "$entries" progress >claims
        "$paths" progress claims payload text out/payload/CopyCandidate.lean out/text/CopyCandidate.lean \
            "$src/walk.lean.inc" >packet
        compile 0 "$out/payload" CopyProgress "$out/payload:$out:$lib"
        compile 1 "$out/text" CopyProgress "$out/text:$out:$lib"
        for dir in payload text; do mv "out/$dir/CopyProgress-axioms.log" "out/$dir/copy-progress-lean.log"; done
        file='copy-progress'
    else
        "$reader" index image >index
        "$object" bindings index image >bindings
        "$object" optimized selected links bindings "$native/TextObject.lean.inc" >candidate
        mkdir -p out/assign
        sh "$native/text_object/replay.sh" "$out/assign" candidate
        "$entries" slots >claims
        "$paths" slots claims payload text assign "$src/assign.lean.inc" >packet
        compile 0 "$out/payload" CopySlot "$out/payload:$lib"
        compile 1 "$out/text" CopySlot "$out/text:$lib"
        compile 2 "$out/assign" AssignSlot "$out/assign:$lib"
        file=link-slot-copies
    fi
    lines=1
fi
"$entries" receipt >receipt
sed "1,${lines}d" receipt >checked
mv checked "out/$file.json"
head -n "$lines" receipt
