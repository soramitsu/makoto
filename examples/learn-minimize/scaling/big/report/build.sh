#!/bin/sh
# Build the archive reader without the benchmark or its optimizer.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=${1:?expected a private build directory}
mkdir -p "$tmp/target/debug"
sh "$root/toolchain/maintainer/reference-input.sh" "$here/src/main.mkt" "$tmp/report-src" \
    binary64 bytes csv decimal float_parse fs -- number > "$tmp/report.input"
"$seed" < "$tmp/report.input" > "$tmp/report.c"
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    "$tmp/report.c" -o "$tmp/target/debug/big_report"
