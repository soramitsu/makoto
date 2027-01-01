#!/usr/bin/env bash
# Bind one immutable image and Core pair to the native observations and claims.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
# shellcheck source=readers.sh
source "$here/readers.sh"
(( $# == 3 )) || exit 2
family=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
mkdir "$work/job"
cp "$2" "$work/job/image"
cp "$3" "$work/job/core"
cd "$work/job"
entries=${MAKOTO_NATIVE_ENTRIES:-$(build_reader saniwa/native_entries)}
reader=${MAKOTO_IMAGE_READER:-$(build_reader image)}
mode=emit
case $family in
    padding) sh "$here/../padding_effects/check.sh" --emit image core >source ;;
    spans|span-transfer|bridge)
        bash "$here/span_goals.sh" "$family" image core >source
        if [[ $family = bridge ]]; then mode=bridge; fi ;;
    tails) sh "$here/tail_goals.sh" image core >source ;;
    guards|guard-controls|scalar|widths|crc-step)
        emitter=${MAKOTO_PORTABLE_GOALS:-$(build_reader portable_goals)}
        "$reader" ranges image core >./ranges
        if [[ $family = guard* ]]; then
            observer=${MAKOTO_GUARD_OBSERVER:-$(build_reader release/guard_observer)}
            lift=${MAKOTO_LINKED_FLOW:-$(build_reader linked_flow)}
            packer=${MAKOTO_RETURN_REPLAY:-$(build_reader release/return_replay)}
            "$reader" index image >./index
            "$reader" linkage image >links
            "$packer" depths index links image >./packet
            head -n1 packet >layout
            sed -n '2p;2q' packet >environment
            tail -n+3 packet >code
            "$lift" batch environment code >marks
            "$packer" pack layout marks >depths
            "$observer" observe >observed
            "$observer" reload >./reload
            cp "$here/guard_proposition.lean.inc" template
        else
            if [[ $family = scalar ]]; then
                "$reader" index image >./index
                "$reader" export image _norito_generated_main >./export
            fi
            cp "$here/entries.json" profile
            cp "$here/equivalent.lean.inc" template
            "$entries" plan "$family" >./plan
            MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(build_reader core_observer)}
            export MAKOTO_CORE_OBSERVER
            MAKOTO_IMAGE_READER=$reader sh "$here/../core_observe.sh" terms image core plan >terms
        fi
        "$entries" "$family" >observations
        "$emitter" observations >source ;;
    *) echo 'unknown portable goal family' >&2; exit 1 ;;
esac
"$entries" "$mode" source
