#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" predicate "$seed" <<'ROWS'
-|graph equality disjunction
0|countdown from 7, 0 rows
3|countdown from 6, 3 rows
10|countdown from 255, 10 rows
128|countdown from 135, 128 rows
248|countdown from 255, 248 rows
65537|countdown from 2, 65537 rows
-|graph callback using full index
-|row and position bit
255|position bit, 255 rows
-|byte parity truth table
-|tree threshold disjunction
-|tree callback on both channels
0|tree depth 1, 0 rows
10|tree depth 1, 5 rows
2|tree depth 1, 1 rows
18|tree depth 1, 9 rows
18|tree depth 4096, 9 rows
18|tree depth 262144, 9 rows
ROWS
