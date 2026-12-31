#!/bin/sh
# The definitions of a package and the equation of each of its specification
# functions, from the production front end and obligation generator.
#   pointwise.sh PACKAGE NEW_DEFINITIONS NEW_OBSERVED
# MAKOTOC and EQUATIONS name the programs, see tools.sh.
set -eu
[ "$#" -eq 3 ] || { echo 'usage: pointwise.sh PACKAGE NEW_DEFINITIONS NEW_OBSERVED' >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../../../.." && pwd -P)
version=$(sed -n 's/^makoto = "0\.\([12]\)\.[0-9]*"$/\1/p' "$1/Kamotsu.toml")
case $version in 1|2) ;; *) echo "pointwise.sh: unknown language version of $1" >&2; exit 1 ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/pointwise.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
"${MAKOTOC:?}" emit-core --std "$root/std" "$1" > "$work/core"
"${EQUATIONS:?}" pointwise "$version" "$work/core" "$2" "$3"
