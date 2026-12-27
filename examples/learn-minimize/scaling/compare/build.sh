#!/bin/sh
# Stage shared trial validation and decimal arithmetic in a disposable package.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir -p "$1/src"
cp "$here/Kamotsu.toml" "$1/"
cp "$here/src/"*.mkt "$here/../summary/src/"number*.mkt "$here/../summary/src/"trial*.mkt "$1/src/"
if ! "${KAMOTSU:-kamotsu}" --package "$1" build > "$1/build.log" 2>&1; then
    cat "$1/build.log" >&2
    exit 1
fi
