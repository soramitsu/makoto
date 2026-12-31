#!/bin/sh
# Build core-tests, which makes the native test suite of a Core program.
#   build.sh COMPILER NEW_PROGRAM
# and the programs of check.sh:
#   build.sh --cases COMPILER NEW_PROGRAM NEW_TESTS
#   build.sh --judge COMPILER NEW_PROGRAM
set -eu
usage() { echo "usage: build.sh [--cases|--judge] COMPILER NEW_PROGRAM [NEW_TESTS]" >&2; exit 2; }
kind=main
count=2
case ${1:-} in
    --cases) kind=cases count=3; shift ;;
    --judge) kind=judge; shift ;;
esac
[ "$#" = "$count" ] || usage
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
out=$(absolute "$2")
tests=
if [ "$kind" = cases ]; then tests=$(absolute "$3"); fi
cd "$root"
standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object
    json_text byte_index file_args file_buffer file_snapshot path fs"
if [ "$kind" = judge ]; then
    modules=toolchain/base/diag
    for m in text value number json report; do modules="$modules toolchain/certify/cert_$m"; done
    modules="$modules toolchain/commands/cmd_lessons toolchain/commands/cmd_report toolchain/driver/dr_native_judge"
    # The module paths have no spaces.
    # shellcheck disable=SC2086
    exec sh toolchain/build-tool.sh "$compiler" toolchain/harness/judge.mkt "$out" --host \
        --std "bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode
        file_snapshot file_buffer binary64 json byte_writer float_shortest" -- $modules
fi
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types"
for m in print diag types spec flow profile body records graph items; do modules="$modules toolchain/validate/val_$m"; done
for m in big heap types code eval sched body world state builtin exec run report options show admit; do
    modules="$modules toolchain/interp/int_$m"
done
for m in text build value owner observe suite cases; do modules="$modules toolchain/harness/th_$m"; done
if [ "$kind" = cases ]; then modules="$modules toolchain/harness/th_tests"; fi
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "toolchain/harness/$kind.mkt" "$out" ${tests:+--tests "$tests"} \
    --std "$standard" -- $modules
