#!/bin/sh
# Stage only the manifest and sources. Keep build artifacts out of the archive.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$1
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
if ! "${KAMOTSU:-kamotsu}" --package "$tmp" build > "$tmp/build.log" 2>&1; then
    tail -50 "$tmp/build.log" >&2
    exit 1
fi
