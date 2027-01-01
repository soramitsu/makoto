#!/bin/sh
# Run one Makoto reader for a benchmark script. The readers inspect images,
# sources and clocks as data. A reader that fails or prints nothing refuses.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    cat <<'TEXT'
usage: native.sh READER [ARGUMENT...]
       native.sh batch MODE IMAGE [ARGUMENT...]
       native.sh --path READER
READER is a package below formal/native/reconciliation, or image. In an
offline kit, its directory lies next to this file. An argument - stands
for a private copy of standard input. batch runs batch_image.sh.
Set MACHO_IMAGE, TIMED_CLOSURE, BATCH_ADAPTER, IMAGE_FIELDS, VECTOR_CHECKS,
PATH_CONTROLS, BASELINE_CHECKS, CAPTURE_ROWS, PROJECTION_INPUTS,
PAYMENT_LINKS or TIMING_REPLAY to use a built reader. Any other is built
once with KAMOTSU into the directory BENCHMARK_TOOLS, or for this call only.
TEXT
}
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    '') usage >&2; exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
readers=$here/../../../../formal/native/reconciliation
work=$(mktemp -d "${TMPDIR:-/tmp}/benchmark-reader.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
tools=${BENCHMARK_TOOLS:-$work}

# reader PACKAGE ; set tool to its executable, which is built at most once.
reader() {
    binary=$1 source=$readers/$1
    case $1 in
        image) tool=${MACHO_IMAGE:-} source=$readers/../image ;;
        timed_closure) tool=${TIMED_CLOSURE:-} ;;
        batch_adapter) tool=${BATCH_ADAPTER:-} ;;
        image_fields) tool=${IMAGE_FIELDS:-} ;;
        vector_checks) tool=${VECTOR_CHECKS:-} ;;
        path_controls) tool=${PATH_CONTROLS:-} ;;
        baseline_checks) tool=${BASELINE_CHECKS:-} ;;
        capture_rows) tool=${CAPTURE_ROWS:-} ;;
        projection_inputs) tool=${PROJECTION_INPUTS:-} ;;
        payment_links) tool=${PAYMENT_LINKS:-} ;;
        replay) tool=${TIMING_REPLAY:-} binary=timing_replay ;;
        *) echo "unknown reader $1" >&2; exit 2 ;;
    esac
    [ -z "$tool" ] || return 0
    tool=$tools/$1.reader
    [ ! -x "$tool" ] || return 0
    [ ! -f "$here/$1/Kamotsu.toml" ] || source=$here/$1
    mkdir "$work/$1"
    cp -R "$source/src" "$source/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    # A rename never shows a half-written program to a second call.
    cp "$work/$1/target/debug/$binary" "$tool.$$"
    mv -f "$tool.$$" "$tool"
}

if [ "$1" = --path ]; then
    [ "$#" = 2 ] || { usage >&2; exit 2; }
    reader "$2"
    [ "$tools" != "$work" ] || [ "$tool" != "$tools/$2.reader" ] ||
        { echo 'set BENCHMARK_TOOLS to keep a built reader' >&2; exit 2; }
    set -- printf '%s\n' "$tool"
elif [ "$1" = batch ]; then
    shift
    reader image; MACHO_IMAGE=$tool
    reader timed_closure; TIMED_CLOSURE=$tool
    case ${1:-} in adapter|adapter-controls) reader batch_adapter; BATCH_ADAPTER=$tool; export BATCH_ADAPTER ;; esac
    export MACHO_IMAGE TIMED_CLOSURE
    set -- bash "$readers/batch_image.sh" "$@"
else
    reader "$1"
    shift
    count=$#
    while [ "$count" != 0 ]; do
        if [ "$1" = - ]; then
            [ -f "$work/input" ] || cat >"$work/input"
            set -- "$@" "$work/input"
        else
            set -- "$@" "$1"
        fi
        shift
        count=$((count-1))
    done
    set -- "$tool" "$@"
fi
"$@" >"$work/answer"
[ -s "$work/answer" ] || { echo 'invalid Core inputs' >&2; exit 1; }
cat "$work/answer"
finished=yes
