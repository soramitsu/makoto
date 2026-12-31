#!/bin/sh
# Run the independent reference implementations against the strictly checked
# binaries. The references of language_tags and ipaddr are in Python, the one
# of http1 is in Makoto. No Python is required in the kit itself.
set -eu
bin=${1:?expected a bootstrap tool directory}
python=$(command -v "${PYTHON:-python3.12}")
here=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conformance.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export PATH=/usr/bin:/bin
for name in language_tags ipaddr; do
    pkg=$here/libraries/$name/conformance
    "$bin/makoto-package" lock "$pkg" > "$work/source.lock"
    "$bin/makoto-package" locked "$pkg" "$work/source.lock" > "$work/input"
    "$bin/makoto-checked" < "$work/input" > "$work/vectors.c"
    # Each reference expects its binary relative to the reference file.
    cp "$pkg/compare.py" "$work/compare.py"
    mkdir -p "$work/target/debug"
    "${CC:-cc}" -O2 -std=c11 -Werror=return-type "$work/vectors.c" -o "$work/target/debug/${name}_vectors"
    "$python" -I "$work/compare.py"
done
BIN=$bin sh "$here/libraries/http1/conformance/test.sh"
