#!/bin/sh
# Build the program of an exported package that needs no C library.
#   program.sh PACKAGE NEW_PROGRAM
# The checked compiler turns every contract of the linked modules into a
# runtime check. CONTRACTS=erased first removes the specification text from the
# code with erase.awk, which leaves the entry conditions of public functions.
# BIN names the toolchain directory.
set -eu
[ "$#" = 2 ] || { echo "usage: program.sh PACKAGE NEW_PROGRAM" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
case ${CONTRACTS:-checked} in
    checked) compiler=makoto-checked ;;
    erased) compiler=makoto-seed ;;
    *) echo "program.sh: CONTRACTS is checked or erased" >&2; exit 2 ;;
esac
if [ -e "$2" ] || [ -L "$2" ]; then echo "program.sh: $2 exists" >&2; exit 2; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-program.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$bin/makoto-package" lock "$1" > "$tmp/lock"
"$bin/makoto-package" locked "$1" "$tmp/lock" > "$tmp/source"
if [ "$compiler" = makoto-seed ]; then
    awk -f "$root/libraries/studies/erase.awk" "$tmp/source" > "$tmp/erased"
    mv "$tmp/erased" "$tmp/source"
fi
"$bin/$compiler" < "$tmp/source" > "$tmp/program.c"
"${CC:-cc}" -std=c11 "${OPTIMIZE:--O2}" -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$tmp/program.c" -o "$tmp/program"
mv "$tmp/program" "$2"
