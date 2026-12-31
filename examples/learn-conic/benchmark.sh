#!/bin/sh
# Learn all four functions and compare them with independent polynomials.
# benchmark.sh [--probes N] [--report FILE]
set -eu
exec sh "$(dirname "$0")/../../toolchain/learn/plane/compare.sh" conic disk 'disk ellipse rotated saddle' "$@"
