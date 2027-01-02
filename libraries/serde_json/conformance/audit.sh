#!/bin/sh
# Review the archived data against read-only copies of the original inputs.
set -eu
if [ "$#" != 4 ]; then
    echo "usage: sh audit.sh MAKOTO_SEED SERDE_JSON_SRC SERDE_CORE_SRC STANDARD_LIBRARY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
sh "$root/toolchain/build-tool.sh" "$1" "$here/audit.mkt" "$tmp/audit" --std "bytes cli fs sha256"
"$tmp/audit" "$2" "$3" "$4" "$here"
