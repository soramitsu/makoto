#!/bin/sh
# Build a program of this directory from the production modules in toolchain/.
#   build.sh COMPILER NEW_PROGRAM calls|duty [NAME=PATH ...]
# calls writes batches of programs with calls, duty the obligations for them.
# NAME=PATH takes the production module NAME from PATH, given without its
# extension. The controls use this for a changed copy of the validator.
# OPTIMIZE has the C compiler's flag.
set -eu
usage() { echo "usage: build.sh COMPILER NEW_PROGRAM calls|duty [NAME=PATH ...]" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
out=$2 program=$3
shift 3
case $program in
    calls) for module in "$here"/gen_*.mkt; do set -- "$@" "$(basename "$module" .mkt)=${module%.mkt}"; done ;;
    duty) ;;
    *) usage ;;
esac
MAKOTO_SEED=$compiler exec sh "$here/../../../lean/audit/NativeProof/production/build.sh" "$here/$program.mkt" "$out" "$@"
