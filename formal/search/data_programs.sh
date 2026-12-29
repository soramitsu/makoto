#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 1 ]; then echo 'Usage: sh data_programs.sh SEED' >&2; exit 2; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
exe=$(sh "$here/programs/build.sh" "$tmp")
"$exe" data "$1" "$here/programs/templates/data.mkt.in"
# The standalone command prints a blank line after the source.
printf '\n'
