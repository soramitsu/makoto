#!/bin/sh
# Build the study of the general fitters with the self-hosted seed.
# build.sh SEED NEW_EXECUTABLE study|study-tests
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
    study) ;;
    study-tests) flags='-O2 -DMAKOTO_TEST' ;;
    *) echo "unknown general program $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/all"
cp "$here"/*.mkt "$here/../real.mkt" "$here/../extrema/heap.mkt" "$tmp/all/"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$here/study.mkt")
# The module list is split on purpose.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/all/study.mkt" "$tmp/src" \
    binary64 bytes decimal json hex little_endian byte_writer -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/driver.c"
if [ "${SANITIZE:-0}" = 1 ]; then
    flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"
fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/driver.c" -o "$output"
