#!/bin/sh
# Compile the writer with a seed compiler.
#   sh build.sh SEED NEW_PROGRAM
# CORE names another directory for the modules of core/, and JSON one for
# those here. check.sh uses both to build programs with errors.
set -eu
seed=${1:?expected a seed compiler}
out=${2:?expected a new program}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
core=${CORE:-$here/../core}
json=${JSON:-$here}
src=$here/../../src
set --
for name in core layout ctext scope typing items value clause build wellformed; do set -- "$@" "$core/$name"; done
for name in canon sections print writer; do set -- "$@" "$json/$name"; done
for name in scan modules symbols tokens number emit lex; do set -- "$@" "$src/$name"; done
exec sh "$here/../../build-tool.sh" "$seed" "$json/main.mkt" "$out" --std sha256 -- "$@"
