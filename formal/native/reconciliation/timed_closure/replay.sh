#!/bin/sh
# Input is freshly generated local source. Never copy an archived object.
set -eu
source_file=$1 tools=$2 reader=$3 candidate=$4
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
cp "$source_file" "$work/AdaptiveCaller.lean"
(
    cd "$work"
    export LEAN_PATH="$PWD" PATH="$tools:$PATH"
    "$tools/lean" -j1 -s65536 -DautoImplicit=false -DwarningAsError=true \
        -o AdaptiveCaller.olean AdaptiveCaller.lean >log 2>&1 ||
        { cat log >&2; exit 1; }
    "$tools/leanchecker" AdaptiveCaller >&2
)
"$reader" caller-replay "$work/AdaptiveCaller.lean" "$work/log" "$candidate"
