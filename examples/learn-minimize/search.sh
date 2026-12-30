#!/bin/sh
# Build the cost::loss session against the checked-out Makoto sources.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/selfhost/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-search.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$root/selfhost/learn/big/build.sh" "$seed" "$tmp/search" search
"$tmp/search" "$@"
