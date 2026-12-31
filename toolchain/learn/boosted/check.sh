#!/bin/sh
# Keep the complete report beside the independent small-grid learner
# and the held-out results published in docs/learn-boosted.md.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boosted.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" boosted "$tmp/study" "$tmp/tests"
"$tmp/tests"
"$tmp/study" > "$tmp/actual"
diff -u "$here/expected.csv" "$tmp/actual"
cat "$tmp/actual"
