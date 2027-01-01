#!/bin/sh
# Read an existing search without a package, model or compiler service.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inspect.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/inspect" inspect
"$tmp/inspect" learn --inspect "$@"
