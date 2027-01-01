#!/bin/sh
# Build one of the observers of this directory against the production modules
# of a source tree. They print what the front end, the interpreter, the C back
# end and the search for native proofs of that tree do.
#   build.sh COMPILER NEW_PROGRAM native_claims|emitted|goal_claims [TREE]
# TREE is another checkout, whose modules, build script and contracts of the
# built-in functions then take part instead of those of this one.
set -eu
usage() { echo "usage: build.sh COMPILER NEW_PROGRAM native_claims|emitted|goal_claims [TREE]" >&2; exit 2; }
[ "$#" = 3 ] || [ "$#" = 4 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
case $3 in native_claims|emitted|goal_claims) ;; *) usage ;; esac
cd "${4:-$here/../../..}"
list=$(sh "$here/modules.sh" "$here/$3.mkt" "$here")
# The module names have no spaces.
# shellcheck disable=SC2046
sh toolchain/build-tool.sh "$compiler" "$here/$3.mkt" "$out" --embed std/intrinsics.spec.mkt \
    --std "$(printf '%s\n' "$list" | sed -n 's/^std //p' | tr '\n' ' ')" -- \
    $(printf '%s\n' "$list" | grep -v '^std ')
