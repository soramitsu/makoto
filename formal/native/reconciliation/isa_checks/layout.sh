#!/bin/sh
# usage: layout.sh Z3 TOOLS IMAGE SAFETY
# Place the objects of the linked image in memory and prove that they are
# separate. SAFETY is the report of access.sh for the same image. Its
# accesses must match the memory operands that the native decoder finds.
# The report goes to standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 4 ]; then
    echo 'usage: layout.sh Z3 TOOLS IMAGE SAFETY' >&2
    exit 2
fi
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-layout.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$3" >"$dir/image"
cat "$4" >"$dir/safety.json"
cd "$dir"
bodies image
: >operands
for name in closure adapter batch; do
    reader found runtime_observer operands "$name" "$name"
    cat found >>operands
done
image=$(digest image)
jq -c --arg image "$image" --slurpfile operands operands \
    '[., $image, ($operands | add)]' safety.json >request.json
addresses request.json report.json
jq . report.json
finished=yes
