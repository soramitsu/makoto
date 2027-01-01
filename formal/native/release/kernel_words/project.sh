#!/usr/bin/env bash
# Replay a single store from the original and altered linked instruction streams.
set -euo pipefail
[[ $# = 6 ]] || exit 1
mode=$1
case $mode in
    header) name=HeaderWordStore; template=header_word_store_kernel; receipt=fixed-header-word.json ;;
    frame) name=FrameWordRange; template=frame_word_range_kernel; receipt=frame-word-range.json ;;
    *) exit 2 ;;
esac
native=$(cd "$(dirname "$0")/../.." && pwd -P)
mkdir -p -- "$6"
out=$(cd "$6" && pwd -P)
work=$(mktemp -d "$out/.word-store.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_KERNEL_WORDS:-$(literal_build release/kernel_words)}
cp "$2" "$work/image"
cp "$3" "$work/core"
cp "$5" "$work/receipt"
"$checker" bind "$mode" "$work/image" "$work/core" "$work/receipt" >"$work/binding"
archive=$(realpath "$4")
cp "$archive" "$work/source"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
project=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
export MAKOTO_CORE_OBSERVER
"$reader" ranges "$work/image" "$work/core" >"$work/ranges"
"$checker" routine "$mode" "$work/image" "$work/core" "$work/ranges" >"$work/routine"
head -n 1 "$work/routine" >"$work/layout"
tail -n +2 "$work/routine" >"$work/code"
"$checker" mutate "$mode" "$work/image" "$work/code" "$work/layout" >"$work/packet"
head -n 1 "$work/packet" >"$work/mutation"
stage=$work/stage
mkdir "$stage"
tail -n +2 "$work/packet" >"$stage/changed-store.macho"
# The independent interpreter supplies terms for each image. Both the
# original source and the wrong-store theorem are checked by Makoto.
observe() {
    MAKOTO_IMAGE_READER=$reader sh "$native/core_observe.sh" frame "$mode-store" "$1" "$work/core" >"$work/terms"
    jq -acjS --rawfile audit "$native/core_axioms.lean.inc" '.+{$audit}' "$work/terms" >"$work/request"
    "$project" word "$work/request"
}
compile() {
    local module=$1 folder=${2:-$stage} hash
    sh "$release/guard_observer/compile.sh" "$folder/$module.lean" "$folder" "$folder${3:+:$3}"
    hash=$("$checker" digest "$folder/$module.lean")
    jq -cn --arg key "$module" --arg value "$hash" '{($key):$value}' >>"$work/modules"
}

here=$release/kernel_words
observe "$work/image" >"$work/projection"
"$checker" project "$mode" "$work/source" "$work/projection" "$release/$template.lean.inc" >"$stage/$name.lean"
compile "$name"
"$checker" axioms "$mode" "$stage/$name-axioms.log" >/dev/null
contract=$here/${name}Interface.lean.inc
if [[ $mode = header ]]; then
    "$checker" interface header "$work/source" "$contract" >"$stage/ArchivedHeaderWordStore.lean"
    compile ArchivedHeaderWordStore
    cp "$contract" "$stage/${name}Interface.lean"
    compile "${name}Interface"
else
    mkdir "$stage/interface"
    "$checker" interface frame "$stage/$name.lean" "$contract" >"$stage/interface/${name}Interface.lean"
    compile "${name}Interface" "$stage/interface" "$(dirname "$archive")"
fi
observe "$stage/changed-store.macho" >"$work/altered"
"$checker" control "$mode" "$work/altered" "$here/${name}Control.lean.inc" >"$stage/Changed$name.lean"
compile "Changed$name"
cp "$here/${name}Boundaries.lean.inc" "$stage/${name}Boundaries.lean"
compile "${name}Boundaries"

jq -ascS --slurpfile mutation "$work/mutation" --slurpfile binding "$work/binding" \
    '{modules:add,mutation:$mutation[0],binding:$binding[0]}' "$work/modules" >"$work/observations"
"$checker" report "$mode" "$work/observations" "$work/source" "$work/code" "$stage/$name.olean" >"$work/result"
jq -aS . "$work/result" >"$work/$receipt"
[[ ! -d $out/$receipt ]] || exit 1
cp -R "$stage/." "$out/"
mv -f "$work/$receipt" "$out/$receipt"
