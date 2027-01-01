#!/bin/sh
# Compile a Flow program through C, for tests only (see flow.awk).
#   sh flowc.sh PROGRAM.flow OUTPUT [RUNTIME.c [OPTIMIZE [OBJECT]]]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
[ "$#" -ge 2 ] || { sed -n '2,3s/^# *//p' "$0" >&2; exit 2; }
runtime=$here/../runtime
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flowc.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
awk -f "$here/flow.awk" < "$1" > "$tmp/body.c"
# Prototypes of all functions go before the first one.
awk '/^HEAD / { next } /^static [^=]*\) \{$/ { sub(/ \{$/, ";"); print > heads } ' heads="$tmp/heads" "$tmp/body.c"
awk -v heads="$tmp/heads" '/^HEAD / { if (!done) while ((getline line < heads) > 0) print line; done = 1; next } { print }' "$tmp/body.c" > "$tmp/program.c"
cc -std=c11 "${4:--O1}" -w -I"$runtime" "$tmp/program.c" "${3:-$runtime/runtime.c}" ${5+"$5"} -o "$2"
