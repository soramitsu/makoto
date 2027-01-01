#!/bin/sh
# Build the program of the guarded lookup and the tests of its modules.
#   build.sh COMPILER NEW_PROGRAM NEW_TESTS
set -eu
if [ "$#" != 3 ]; then echo "usage: build.sh COMPILER NEW_PROGRAM NEW_TESTS" >&2; exit 2; fi
case "$1" in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case "$2" in /*) program=$2 ;; *) program=$PWD/$2 ;; esac
case "$3" in /*) tests=$3 ;; *) tests=$PWD/$3 ;; esac
cd "$(dirname "$0")/../../.."
. toolchain/learn/lookup_command/modules.sh
# The module list is split on purpose.
# shellcheck disable=SC2086
exec sh toolchain/build-tool.sh "$compiler" toolchain/learn/lookup_command/main.mkt "$program" --tests "$tests" --host --std "$STD" -- $MODULES
