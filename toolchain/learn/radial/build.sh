#!/bin/sh
# Build a radial program from this checkout with the self-hosted seed.
# build.sh SEED NEW_EXECUTABLE cover|first|panel|thin, or one of them with -tests
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:?expected the self-hosted Makoto seed}
output=${2:?expected a new executable path}
mode=${3:?expected a program name}
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
flags=-O2
standard=''
floats='binary64 float_parse bytes decimal json hex little_endian byte_writer float_shortest fs'
case $mode in
    cover) entry=cover ;;
    cover-tests) entry=cover; flags='-O2 -DMAKOTO_TEST' ;;
    first) entry=first; standard='decimal integer bytes' ;;
    first-tests) entry=first; standard='decimal integer bytes'; flags='-O2 -DMAKOTO_TEST' ;;
    panel) entry=panel; standard=$floats ;;
    panel-tests) entry=panel; standard=$floats; flags='-O2 -DMAKOTO_TEST' ;;
    thin) entry=thin; standard=$floats ;;
    thin-tests) entry=thin; standard=$floats; flags='-O2 -DMAKOTO_TEST' ;;
    *) echo "unknown radial program $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-radial.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/all"
cp "$here"/*.mkt "$here/../real.mkt" "$here/../extrema/heap.mkt" "$here/../conic/curve.mkt" "$tmp/all/"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$here/$entry.mkt")
# Both module lists are split on purpose.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/all/$entry.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/driver.c" -o "$output"
