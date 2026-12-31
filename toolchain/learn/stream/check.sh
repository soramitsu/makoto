#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
sh "$here/../paired-check.sh" stream "$seed" <<'ROWS'
-|graph pulse
0|graph pulse, 0 rows
257|graph pulse, 257 rows
65537|graph pulse, 65537 rows
1048577|graph pulse, 1048577 rows
-|graph feature sum
77824|graph feature sum, 77824 rows
-|graph position
70000|graph position, 70000 rows
-|tree swap
2|tree swap, depth 1, 1 rows
131074|tree swap, depth 1, 65537 rows
140000|tree swap, depth 4096, 70000 rows
131074|tree swap, depth 262144, 65537 rows
-|tree node count
524288|tree node count, 262144 rows
ROWS
