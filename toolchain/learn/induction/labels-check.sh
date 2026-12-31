#!/bin/sh
# The report includes the blind suffix and positive controls at each limit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-labels.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" audit_labels "$tmp/study" "$tmp/tests"
"$tmp/tests"
"$tmp/study" > "$tmp/report"
diff -u "$here/labels.csv" "$tmp/report"
cat "$tmp/report"
