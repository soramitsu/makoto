#!/bin/sh
# Build a private copy for the CLI and for imported timing analyses.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$1
mkdir -p "$tmp"
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cp "$here"/../summary/src/number*.mkt "$here"/../summary/src/trial*.mkt "$tmp/src/"
cp "$here"/../compare/src/stats*.mkt "$tmp/src/"
if ! "${KAMOTSU:-kamotsu}" --package "$tmp" build > "$tmp/build.log" 2>&1; then
    tail -50 "$tmp/build.log" >&2
    exit 1
fi
