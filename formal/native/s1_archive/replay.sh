#!/bin/sh
# One checked module, including the extra short-controls axiom audit.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$1 group=$2 name=$3
case "$group" in ''|.|..|*[!a-zA-Z0-9_-]*) exit 2;; esac
case "$name" in ''|.*|*.|*..*|*[!a-zA-Z0-9_.]*) exit 2;; esac
cd "$root/$group"
LEAN_PATH=$root/$group
if [ "$group" != shared ]; then LEAN_PATH=$LEAN_PATH:$root/shared; fi
export LEAN_PATH LEAN_NUM_THREADS=1
file=$(printf %s "$name" | tr . /)
run_lean() { lean -j1 -s131072 -M6500 -DwarningAsError=true "$@"; }
run_lean -o "$file.olean" "$file.lean"
leanchecker "$name"
if [ "$name" = CoreVCNativeShortControls ]; then
    run_lean --stdin <"$here/../../lean/audit/S1/render/templates/direct/Audit.lean.in"
fi
