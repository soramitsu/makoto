#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
library=$here/../../../../native/core_tree
mkdir -p "$1/core_tree"
cp -R "$library/src" "$library/Kamotsu.toml" "$1/core_tree/"
cp -R "$here/src" "$1/"
sed 's|"../../../../native/core_tree"|"core_tree"|' "$here/Kamotsu.toml" > "$1/Kamotsu.toml"
"${2:-${KAMOTSU:-kamotsu}}" --package "$1" build >&2
