#!/bin/sh
# Check the parameter ranges, build a second package with the generated
# expression, and run its Core both ways through the interpreter.
#   shape_check.sh COMPILER MAKOTOC [SHAPES]
set -eu
if [ "$#" != 2 ] && [ "$#" != 3 ]; then echo "usage: shape_check.sh COMPILER MAKOTOC [SHAPES]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-shapes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
makotoc=$2
shapes=${3:-$tmp/shapes}
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp"
mkdir -p "$HOME" "$XDG_CACHE_HOME" "$tmp/rows" "$tmp/layouts/src"
if [ "$#" = 2 ]; then sh "$here/shape_build.sh" "$1" "$shapes"; fi

source=$tmp/layouts/src/layouts.mkt
cp "$here/cases/layouts/Kamotsu.toml" "$tmp/layouts/"
cp "$here/cases/layouts/src/layouts.mkt" "$source"
compile() {
    "$makotoc" emit-core "$tmp/layouts" > "$tmp/$1.json" 2> "$tmp/$1.log" || { cat "$tmp/$1.log" >&2; return 1; }
    grep 'proof replay accepted all [0-9][0-9]* obligations' "$tmp/$1.log" >&2 || { cat "$tmp/$1.log" >&2; return 1; }
}
compile original
"$shapes" "$tmp/original.json" "$tmp/rows" --emit "$source" > "$tmp/generated.mkt"
test -s "$tmp/generated.mkt"
mv "$tmp/generated.mkt" "$source"
compile generated
"$shapes" "$tmp/generated.json" "$tmp/rows" --generated
echo "Search ranges and nested record reconstruction passed"
