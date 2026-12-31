#!/bin/sh
# Freeze the deterministic columns only. Timings vary with host load.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-induction.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" induction_ranking "$tmp/study" "$tmp/tests"
"$tmp/tests"
"$tmp/study" > "$tmp/report"
LC_ALL=C awk -F, '
    NF != 13 { exit 1 }
    NR == 1 && $13 != "median_ns" { exit 1 }
    NR > 1 && $13 !~ /^(0|[1-9][0-9]*)$/ { exit 1 }
' "$tmp/report"
cut -d, -f1-12 "$tmp/report" > "$tmp/actual"
diff -u "$here/expected.csv" "$tmp/actual"
cat "$tmp/report"
