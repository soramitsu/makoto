#!/bin/sh
# The counts are the published survey results, checked independently of
# the new fitter. Compare the complete CSV, including the pruning control.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tree-budget.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" tree_budget "$tmp/survey" "$tmp/tests"
"$tmp/tests"
"$tmp/survey" > "$tmp/actual"
cat > "$tmp/expected" <<'CSV'
family,tables,bounded_d2,tree_d2,pruned_d2,tree_any,auto_any,bounded_cheaper,cheaper_no_extra_error
four_bands,455,455,449,449,455,455,6,6
eight_levels,65536,62464,51298,51298,65536,65536,14676,3465
two_of_nine_xor,36,36,35,35,35,36,0,0
CSV
diff -u "$tmp/expected" "$tmp/actual"
cat "$tmp/actual"
