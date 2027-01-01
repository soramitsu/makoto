#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" function "$seed" <<'ROWS'
-|graph learned full position
0|graph 0, 0 rows
3|graph 30, 3 rows
448|graph 191, 448 rows
512|graph 255, 512 rows
-|tree two learned context thresholds
580|tree depth 1, 290 rows
662|tree depth 1, 331 rows
1024|tree depth 4096, 512 rows
610|tree depth 262144, 305 rows
-|full position bit test
-|full position parity table
ROWS
sh "$here/../writers/check.sh" "$seed"
