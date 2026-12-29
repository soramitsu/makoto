#!/bin/sh
# Check every row and every displayed digit in both archived studies.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/check-regions.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/../regions.sh" > "$tmp/first"
"$here/../regions.sh" --searches "$here/searches-repeat.csv.gz" > "$tmp/second"
cd "$tmp"
shasum -a 256 -c <<'HASHES'
3860ecdf8a2ff52763061452bcbd3a41b0fdd3e754ae0296ac693cf08cf53ef3  first
383cf359d6cd30790a92021ff142ed7a0dfe5ff8f3817c729fefa997a17a70fe  second
HASHES
