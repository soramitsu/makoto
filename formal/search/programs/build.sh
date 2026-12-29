#!/bin/sh
# Build once in a private staging directory owned by the caller.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 1 ] || [ ! -d "$1" ]; then
    echo "Usage: sh programs/build.sh WORK_DIRECTORY" >&2
    exit 2
fi
if [ -n "${MAKOTO_PROGRAMS:-}" ]; then
    test -f "$MAKOTO_PROGRAMS" && test -x "$MAKOTO_PROGRAMS" || exit 2
    printf '%s\n' "$MAKOTO_PROGRAMS"
    exit 0
fi
dir=$(mktemp -d "$1/generator.XXXXXXXX")
cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
"${KAMOTSU:-kamotsu}" --package "$dir" build >&2
printf '%s\n' "$dir/target/debug/programs"
