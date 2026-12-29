#!/usr/bin/env bash
# All symbol, section and link observations use the same private image.
# The measured image is needed only for the full comparison.
set -euo pipefail
source "$(dirname "$0")/linked_image.sh"
usage() {
    echo 'usage: bash boundary_image.sh --image FILE (--run DELTA_RUN | --controls)' >&2
    exit "$1"
}
image=
run=
controls=no
while (( $# )); do
    case "$1" in
        --image) [[ $# -ge 2 && -z $image ]] || usage 2
            image=$2; shift 2 ;;
        --run) [[ $# -ge 2 && -z $run ]] || usage 2
            run=$2; shift 2 ;;
        --controls) controls=yes; shift ;;
        -h|--help) usage 0 ;;
        *) usage 2 ;;
    esac
done
[[ $image && ( ( $run && $controls == no ) || ( ! $run && $controls == yes ) ) ]] || usage 2
reservation_init
linked_snapshot "$image"
"$MAKOTO_IMAGE_READER" code "$work/program" "$here/boundary_bindings/reservation.json" >"$work/code"
if [[ $controls == yes ]]; then
    "$BOUNDARY_BINDINGS" storage-controls "$work/index" "$work/code" "$work/program"
    exit
fi
[[ -f $run/measure && ! -L $run/measure ]] || { echo 'missing measured image' >&2; exit 1; }
cp "$run/measure" "$work/measure"
BOUNDED_WORDS=${BOUNDED_WORDS:-$(build_reader bounded_words)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(build_reader timed_closure)}
"$MAKOTO_IMAGE_READER" code "$work/program" "$here/boundary_bindings/bridge.json" >"$work/bridge"
"$MAKOTO_IMAGE_READER" code "$work/measure" "$here/bounded_words/previous.json" >"$work/previous"
"$BOUNDED_WORDS" kernel "$work/bridge" "$work/previous" >"$work/kernel"
frame=$("$TIMED_CLOSURE" frame "$work/kernel")
"$BOUNDARY_BINDINGS" storage "$work/index" "$work/code" "$work/program" >"$work/layout"
"$BOUNDED_WORDS" storage "$work/code" "$work/layout" >"$work/storage"
"$MAKOTO_IMAGE_READER" code "$work/program" "$here/bounded_words/retry.json" >"$work/case"
"$BOUNDED_WORDS" retry "$work/case" >"$work/retry"
"$BOUNDED_WORDS" sections "$work/index" "$work/program" >"$work/sections"
"$BOUNDED_WORDS" report "$work/bridge" "$work/previous" "$work/storage" "$work/retry" "$work/sections" "$frame"
