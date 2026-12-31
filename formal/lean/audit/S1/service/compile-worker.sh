#!/bin/sh
# Build the unmodified production observer for the worker variants.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
sh "$here/observers/build.sh" "${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}" "$1/observe" production
