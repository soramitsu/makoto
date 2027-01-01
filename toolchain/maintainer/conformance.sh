#!/bin/sh
# Compare three libraries with their independent references. Each script builds
# the library plain and with contracts checked.
set -eu
bin=${1:?expected a bootstrap tool directory}
here=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
bin=$(CDPATH='' cd "$bin" && pwd)
export PATH=/usr/bin:/bin
for name in language_tags ipaddr; do
    BIN=$bin sh "$here/libraries/$name/conformance/compare.sh"
done
BIN=$bin sh "$here/libraries/http1/conformance/test.sh"
