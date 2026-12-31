#!/bin/sh
# Build one observer of the production modules in toolchain/.
#   build.sh OBSERVER.mkt NEW_PROGRAM [NAME=PATH ...]
# The modules that the observer uses are found in its text and in theirs.
# NAME=PATH takes the module NAME from PATH (without its extension) instead
# of toolchain/. The mutation controls use this for a changed copy, and a
# program for a module of an audit package.
# MAKOTO_SEED names the compiler, OPTIMIZE the C compiler's flag.
set -eu
[ "$#" -ge 2 ] || { echo "usage: build.sh OBSERVER.mkt NEW_PROGRAM [NAME=PATH ...]" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
main=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
shift 2
# modules.awk separates the pairs by spaces.
for pair do
    case $pair in *[[:space:]]*|=*|*=) echo "build.sh: bad replacement $pair" >&2; exit 2 ;; [a-z]*=/*) ;; *) echo "build.sh: bad replacement $pair" >&2; exit 2 ;; esac
done
compiler=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
case $compiler in /*) ;; *) compiler=$PWD/$compiler ;; esac
found=$( (cd "$root" && for part in base syntax core image validate front interp obligations nativeproof nativesearch certify cgen; do
    ls "toolchain/$part"/*.mkt; done) | awk -v root="$root" -v main="$main" -v replaced="$*" -f "$here/modules.awk")
standard=$(printf '%s\n' "$found" | sed -n 's/^std //p')
modules=$(printf '%s\n' "$found" | sed -n 's/^module //p')
# Module paths have no spaces: the checkout and the changed copies are named
# by this directory's scripts.
# shellcheck disable=SC2086
sh "$root/toolchain/build-tool.sh" "$compiler" "$main" "$out" --std "$standard" -- $modules
