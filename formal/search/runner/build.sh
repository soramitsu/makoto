#!/bin/sh
# Build once in a private staging directory owned by the caller.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 1 ] || [ ! -d "$1" ]; then
    echo "Usage: sh runner/build.sh WORK_DIRECTORY" >&2
    exit 2
fi
if [ -n "${MAKOTO_SEARCH_RUNNER:-}" ]; then
    test -f "$MAKOTO_SEARCH_RUNNER" && test -x "$MAKOTO_SEARCH_RUNNER" || exit 2
    printf '%s\n' "$MAKOTO_SEARCH_RUNNER"
    exit 0
fi
dir=$(mktemp -d "$1/runner.XXXXXXXX")
cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
"${KAMOTSU:-kamotsu}" --package "$dir" build >&2
printf '%s\n' "$dir/target/debug/search_runner"
