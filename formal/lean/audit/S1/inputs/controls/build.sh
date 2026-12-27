#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cp -R "$here/src" "$here/Kamotsu.toml" "$1/"
"${2:-${KAMOTSU:-kamotsu}}" --package "$1" build >&2
