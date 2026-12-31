#!/bin/sh
# Build an extrema program from this checkout with the self-hosted seed.
# build.sh SEED NEW_EXECUTABLE panel|transits|policies|windows|sensors|tests
# or sample.mkt, any program that uses these modules,
# or open|open_policies|transfer|multiscale|earthquakes|cross_domain|pilot|online|lengths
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
entry=$here/$mode.mkt
flags=-O2
standard=''
floats='binary64 float_parse bytes decimal json hex little_endian byte_writer float_shortest fs'
case $mode in
    panel|transits|policies|windows) ;;
    sensors|open|open_policies|transfer|multiscale|earthquakes|cross_domain|pilot|online|lengths) standard=$floats ;;
    tests) standard=$floats; flags='-O2 -DMAKOTO_TEST' ;;
    *.mkt) entry=$mode; mode=program; standard=$floats ;;
    *) echo "unknown extrema program $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/all"
cp "$here"/*.mkt "$here/../real.mkt" "$tmp/all/"
cp "$entry" "$tmp/all/$mode.mkt"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$entry")
# Both module lists are split on purpose.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/all/$mode.mkt" "$tmp/src" \
    $standard -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
if [ "$(uname -s)" = Darwin ]; then
    # The default clock on macOS advances in whole microseconds.
    sed 's/CLOCK_MONOTONIC,/CLOCK_MONOTONIC_RAW,/' "$tmp/driver.c" > "$tmp/raw.c"
    mv "$tmp/raw.c" "$tmp/driver.c"
fi
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/driver.c" -o "$output"
