#!/bin/sh
# Exercise the earlier ctypes.CDLL loader and unconditional Q48 rounding.
set -eu
RETRACED=1 exec "$(dirname "$0")/../benchmark.sh" --policy retraced "$@"
