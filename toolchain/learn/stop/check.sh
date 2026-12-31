#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" stop "$seed" <<'ROWS'
-|graph threshold
0|countdown from 3, 0 rows
8|countdown from 11, 8 rows
10|countdown from 255, 10 rows
128|countdown from 131, 128 rows
252|countdown from 255, 252 rows
-|capped graph repeat
65537|unseen repeat, 65537 rows
-|tree crossing
0|tree depth 1, 0 rows
16|tree depth 1, 8 rows
2|tree depth 1, 1 rows
254|tree depth 1, 127 rows
256|tree depth 4096, 128 rows
256|tree depth 262144, 128 rows
-|tree context endpoint
255|tree context endpoint, 255 rows
ROWS
