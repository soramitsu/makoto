#!/usr/bin/env bash
# Both reports use the same authenticated, private snapshot of the
# measured binary and the same symbol and relocation observations.
set -euo pipefail
. "$(dirname "$0")/reservation_host.sh"
stage=$1
shift
case "$stage" in capture|seed) ;; *) exit 2 ;; esac
usage() {
    echo "usage: bash $0 $stage --run DELTA_RUN [--controls]" >&2
    exit "$1"
}
run=
controls=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        --run) [ "$#" -ge 2 ] && [ -z "$run" ] || usage 2
            run=$2
            shift 2 ;;
        --controls) controls=yes; shift ;;
        -h|--help) usage 0 ;;
        *) usage 2 ;;
    esac
done
[ -n "$run" ] || usage 2
reservation_init
MEASURED_CODE=${MEASURED_CODE:-$(build_reader measured_code)}
"$MEASURED_CODE" snapshot "$run" "$work/measure" >"$work/evidence"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
"$MAKOTO_IMAGE_READER" index "$work/measure" >"$work/index"
"$MAKOTO_IMAGE_READER" code "$work/measure" "$here/measured_code/symbols.json" >"$work/code"
read_image() {
    "$MEASURED_CODE" "$1" "$work/$2" "$work/code" "$work/index" "$work/measure"
}
read_image capture evidence >"$work/capture"
case "$stage/$controls" in
    capture/no) cat "$work/capture" ;;
    capture/yes)
        CAPTURE_ROWS=${CAPTURE_ROWS:-$(build_reader capture_rows)}
        read_image request capture >"$work/request"
        "$CAPTURE_ROWS" image "$work/request" >"$work/edits"
        read_image controls edits ;;
    seed/no) read_image seed capture ;;
    seed/yes) read_image seed-controls capture ;;
esac
