#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" generalize "$seed" <<'ROWS'
-|graph residue and affine deadline
0|odd graph 255, 0 rows
3|odd graph 13, 3 rows
259|odd graph 1, 259 rows
0|odd graph 129, 0 rows
763|odd graph 253, 763 rows
1526|fixed guard and evolving second channel
-|tree two-term affine deadline
536|odd tree (1, 1) depth 1
1432|odd tree (129, 33) depth 1
3076|odd tree (255, 255) depth 1
1564|odd tree (3, 255) depth 4096
2028|odd tree (247, 5) depth 262144
-|byte residue
-|row and context beyond 65535
ROWS
