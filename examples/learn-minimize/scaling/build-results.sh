#!/bin/sh
# Stage both packages in a private tree so a run never rewrites their locks.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pkg=$1/examples/learn-minimize/scaling/results
lib=$1/libraries/serde_json
mkdir -p "$pkg" "$lib"
cp -R "$here/results/src" "$here/results/Kamotsu.toml" "$pkg/"
mkdir -p "$lib/src"
# Only the pure shortest-decimal formatter is required by this driver.
cp "$here"/../../../libraries/serde_json/src/json_float*.mkt "$lib/src/"
sed 's/^modules = .*/modules = ["json_float"]/' "$here/../../../libraries/serde_json/Kamotsu.toml" > "$lib/Kamotsu.toml"
"${2:-kamotsu}" --package "$pkg" build >&2
cp "$pkg/target/debug/scale_results" "$1/scale_results"
