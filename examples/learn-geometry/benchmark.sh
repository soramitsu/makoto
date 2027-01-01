#!/bin/sh
# Learn all five functions and compare them with independent formulas.
# benchmark.sh [--probes N] [--report FILE]
set -eu
exec sh "$(dirname "$0")/../../toolchain/learn/plane/compare.sh" geometry diagonal \
    'diagonal stripe tilt slope band' --probes 24 "$@"
