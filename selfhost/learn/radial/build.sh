#!/bin/sh
# Build a radial generator from this checkout with the self-hosted seed.
# build.sh SEED NEW_EXECUTABLE cover|first|cover-tests|first-tests
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:?expected the self-hosted Makoto seed}
output=${2:?expected a new executable path}
mode=${3:?expected a generator name}
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
flags=-O2
standard=''
case $mode in
    cover) entry=cover ;;
    cover-tests) entry=cover; flags='-O2 -DMAKOTO_TEST' ;;
    first) entry=first; standard='decimal integer bytes' ;;
    first-tests) entry=first; standard='decimal integer bytes'; flags='-O2 -DMAKOTO_TEST' ;;
    *) echo "unknown radial generator $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-radial.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# The standard module list is split on purpose.
sh "$root/selfhost/maintainer/reference-input.sh" "$here/$entry.mkt" "$tmp/src" \
    $standard -- draw > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/driver.c" -o "$output"
