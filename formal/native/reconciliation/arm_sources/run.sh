#!/bin/sh
# Commands are supplied as individual arguments. No Makefile is executed.
set -eu
if [ -n "${ARM_SOURCES:-}" ]; then
    exec "$ARM_SOURCES" "$@"
fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
"$work/target/debug/arm_sources" "$@"
