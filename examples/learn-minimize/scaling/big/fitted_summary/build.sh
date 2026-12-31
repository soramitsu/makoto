#!/bin/sh
# Read archived trials with the pinned seed, independently of model fitting.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=${1:?expected a private build directory}
sh "$root/toolchain/maintainer/reference-input.sh" "$here/src/main.mkt" "$tmp/summary-src" \
    bytes csv decimal fs -- > "$tmp/summary.input"
"$seed" < "$tmp/summary.input" > "$tmp/summary.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    "$@" "$tmp/summary.c" -o "$tmp/fitted_summary"
