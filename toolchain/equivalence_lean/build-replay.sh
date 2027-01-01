#!/bin/sh
# Build the command that lets the pinned Lean answer a text of build.sh's
# command, and the tests of its rules.
#   build-replay.sh COMPILER NEW_PROGRAM NEW_TESTS
# Everything that starts a program or measures Lean is toolchain/lean's.
set -eu
[ "$#" = 3 ] || { echo "usage: build-replay.sh COMPILER NEW_PROGRAM NEW_TESTS" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
case $3 in /*) tests=$3 ;; *) tests=$PWD/$3 ;; esac
cd "$root"
modules="toolchain/base/diag"
for m in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
    modules="$modules toolchain/certify/cert_$m"
done
modules="$modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/cgen/cg_text toolchain/cgen/cg_files"
for m in target archive base; do modules="$modules toolchain/recipe/rc_$m"; done
for m in evidence process measure toolchain verdict; do modules="$modules toolchain/lean/ln_$m"; done
modules="$modules toolchain/equivalence_lean/el_replay toolchain/equivalence_lean/el_replay_test"
# The module paths have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" toolchain/equivalence_lean/replay.mkt "$out" --tests "$tests" --host --std "bytes
    little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot
    file_buffer binary64 json byte_writer float_shortest" -- $modules
