#!/bin/sh
# Run the scheduler of toolchain/interp on the recorded test program.
#   observe.sh NEW_DIRECTORY
# The directory gets the program as tasks.json and the transcript as
# observed. COOPERATIVE_OBSERVER names a built observer. Without it this
# script builds one with makoto-seed from MAKOTO_TOOLS.
set -eu
[ "$#" = 1 ] || { echo 'usage: observe.sh NEW_DIRECTORY' >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
mkdir -p "$(dirname "$1")"
mkdir "$1"
out=$(CDPATH='' cd -- "$1" && pwd -P)
observer=${COOPERATIVE_OBSERVER:-}
if [ -z "$observer" ]; then
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    tools=${MAKOTO_TOOLS:-$here/../../../target/toolchain}
    observer=$tmp/task-observer
    sh "$here/observer/build.sh" "$tools/makoto-seed" "$observer" >&2
fi
"$observer" "$here/observer/tasks.json" "$here/observer/lock.json" "$out/observed"
cp "$here/observer/tasks.json" "$out/tasks.json"
echo 'Makoto observer passed'
