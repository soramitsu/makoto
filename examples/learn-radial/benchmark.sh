#!/bin/sh
# Learn all four functions and compare them with independent formulas.
# benchmark.sh [--probes N] [--report FILE]
set -eu
exec sh "$(dirname "$0")/../../toolchain/learn/plane/compare.sh" radial quartic 'ring quartic frame shells' "$@"
