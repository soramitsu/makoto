#!/bin/sh
# Collect independent observations using a single frozen encoder binder.
set -eu
[ "$#" -ge 4 ] || exit 2
binder=$1 task=$2 image=$3 output=$4
shift 4
native=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/encoder-observe.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
observer() {
    "${PYTHON:-python3}" -IB "$native/prepared_frame.py" "$@"
}
case $task in
    obligation)
        [ "$#" = 2 ] || exit 2
        "$binder" checked "$1" >"$work/core"
        observer --release-obligation "$image" "$work/core" "$work/goal" "$work/receipt"
        "$binder" pretty "$work/receipt" >"$work/result"
        mv "$work/goal" "$2" ;;
    preflight)
        [ "$#" = 2 ] || exit 2
        observer --guards --release --image "$image" --core "$1" --output "$2" >"$work/receipt"
        "$binder" pretty "$work/receipt" >"$work/result" ;;
    crc64)
        [ "$#" = 0 ] || exit 2
        sh "$native/crc64_edges.sh" --image "$image" --symbol _mk_crc64_update \
            --mutations --receipt "$work/receipt"
        "$binder" pretty "$work/receipt" >"$work/result" ;;
    progress)
        [ "$#" = 1 ] || exit 2
        sh "$native/release/crc64_progress.sh" --image "$image" --timed --out "$1" >/dev/null
        "$binder" pretty "$1/progress.json" >"$work/result" ;;
    frame)
        [ "$#" = 2 ] || [ "$#" = 3 ] || exit 2
        stage=$1 traces=$2
        shift 2
        observer --release-frame "$image" "$stage" "$work/receipt" "$work/rows" "$@"
        "$binder" traces "$work/rows" >"$work/traces"
        "$binder" pretty "$work/receipt" >"$work/result"
        mv "$work/traces" "$traces" ;;
    *) exit 2 ;;
esac
[ ! -d "$output" ]
mv "$work/result" "$output"
