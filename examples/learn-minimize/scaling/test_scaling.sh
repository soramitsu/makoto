#!/bin/sh
# Archived comparisons are independent of COCO. Live controls also
# exercise the actual callback, historical point traces and Q48 grid.
set -eu
cd "$(dirname "$0")"
case "$*" in
    ''|--live) ;;
    -h|--help) echo 'usage: ./test_scaling.sh [--live]'; exit 0 ;;
    *) exit 2 ;;
esac
./summary/check.sh
./compare/check.sh
./coco/history.sh
./studies/check.sh
if [ "${1:-}" = --live ]; then
    ./coco/test.sh
    ./trace/test.sh
fi
