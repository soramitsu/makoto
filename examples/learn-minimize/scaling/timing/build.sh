#!/bin/sh
# Keep the same private executable path for the archive and study readers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=${1:?expected a private output directory}
mkdir -p "$tmp/target/debug"
sh "$root/toolchain/maintainer/reference-input.sh" "$here/timing/src/main.mkt" "$tmp/timing-src" \
    binary_io bytes binary64 csv decimal float_parse fs -- returns > "$tmp/timing.input"
"$seed" < "$tmp/timing.input" > "$tmp/timing.c"
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    "$tmp/timing.c" -o "$tmp/target/debug/target_time"
