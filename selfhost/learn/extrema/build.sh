#!/bin/sh
# Build an extrema program from this checkout with the self-hosted seed.
# build.sh SEED NEW_EXECUTABLE panel|transits|policies|windows|tests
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
case $mode in
    panel|transits|policies|windows) ;;
    tests) flags='-O2 -DMAKOTO_TEST' ;;
    *) echo "unknown extrema program $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules=$(sed -n 's/^mod \([a-z]*\);$/\1/p' "$here/$mode.mkt")
# The module list is split on purpose.
sh "$root/selfhost/maintainer/reference-input.sh" "$here/$mode.mkt" "$tmp/src" \
    -- $modules > "$tmp/input"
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
