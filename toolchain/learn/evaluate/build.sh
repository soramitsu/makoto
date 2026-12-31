#!/bin/sh
# build.sh COMPILER NEW_DIRECTORY
set -eu
[ "$#" = 2 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir -m 700 "$2"
cp "$here/runner.mkt" "$2/"
jobs=''
for part in rows report failure link; do
    sh "$here/$part-build.sh" "$1" "$2/$part" & jobs="$jobs $!"
done
sh "$here/meter/build.sh" "$1" "$2/meter" & jobs="$jobs $!"
status=0
for job in $jobs; do wait "$job" || status=1; done
exit "$status"
