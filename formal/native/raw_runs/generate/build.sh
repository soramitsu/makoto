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
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
production=$root/formal/lean/audit/NativeProof/production
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
out=$2 program=$3
shift 3
own=
case $program in
    calls) for module in "$here"/gen_*.mkt; do own="$own $(basename "$module" .mkt)=${module%.mkt}"; done ;;
    duty) ;;
    *) usage ;;
esac
# modules.txt has every production module of the two programs. The study's
# reader measures the same files, so a module that is missing there is an error.
missing=$( (cd "$root" && for part in base syntax core image validate front interp obligations nativeproof; do
    ls "toolchain/$part"/*.mkt; done) |
    awk -v root="$root" -v main="$here/$program.mkt" -v replaced="$own" -f "$production/modules.awk" |
    sed -e 's|^std |std/|' -e "s|^module $root/||" -e 's|^module ||' -e '/^formal\/native\/raw_runs\/generate\//d' |
    awk -v list="$here/modules.txt" 'BEGIN { while ((getline name < list) > 0) known[name] = 1 } !($0 in known)')
[ -z "$missing" ] || { echo "build.sh: modules.txt lacks $missing" >&2; exit 1; }
# The paths of the checkout have no spaces.
# shellcheck disable=SC2086
MAKOTO_SEED=$compiler exec sh "$production/build.sh" "$here/$program.mkt" "$out" $own "$@"
