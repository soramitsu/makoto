#!/bin/sh
# Compile only the shortest-decimal formatter needed from serde_json.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=${1:?expected a private output directory}
mkdir "$tmp/results-src"
cp "$root"/libraries/serde_json/src/json_float*.mkt "$tmp/results-src/"
{
    echo 'mod json_float;'
    cat "$here/results/src/main.mkt"
} > "$tmp/results-src/main.mkt"
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/results-src/main.mkt" "$tmp/results-frame" \
    binary_io binary64 bytes decimal sha256 fs mt19937 -- json_float > "$tmp/results.input"
"$seed" < "$tmp/results.input" > "$tmp/results.c"
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    "$tmp/results.c" -o "$tmp/scale_results"
