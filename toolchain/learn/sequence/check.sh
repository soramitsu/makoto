#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" sequence "$seed" <<'ROWS'
-|countdown, 16 graphs
0|countdown, 1 vertex, 0 rows
255|countdown, 1 vertex, 255 rows
56|countdown, 8 vertices, 56 rows
255|countdown, 4096 vertices, 255 rows
-|weighted switch, 16 graphs
0|weighted switch, 1 vertex, 0 rows
765|weighted switch, 1 vertex, 255 rows
240|weighted switch, 8 vertices, 80 rows
765|weighted switch, 4096 vertices, 255 rows
-|transfer, 16 trees
0|transfer, depth 1, 0 rows
510|transfer, depth 1, 255 rows
112|transfer, depth 8, 56 rows
510|transfer, depth 4096, 255 rows
510|transfer, depth 262144, 255 rows
ROWS
