#!/bin/sh
# Scan only the ARM64 functions bound to the retained Core entry table.
set -eu
umask 077
[ "$#" = 2 ] || { echo "usage: $0 IMAGE CORE" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
# shellcheck source=readers.sh
. "$here/readers.sh"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
reader=${MAKOTO_IMAGE_READER:-$(build_reader image)}
entries=${MAKOTO_NATIVE_ENTRIES:-$(build_reader saniwa/native_entries)}
goals=${MAKOTO_LENGTH_LOOPS:-$(build_reader length_loops)}
mkdir "$work/job"
cp "$1" "$work/job/image"
cp "$2" "$work/job/core"
cd "$work/job"
"$reader" ranges image core >./ranges
"$entries" names >rows
"$goals" image rows "$here/length_loop_claim.lean.inc"
