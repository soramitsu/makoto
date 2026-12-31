#!/bin/sh
# usage: access.sh Z3 TOOLS IMAGE [--mutations]
# Check every memory access of the batch, the adapter and the closure in
# the linked image, and the eight address spans. --mutations also explores
# the edited bodies. The report goes to standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ] || [ "${4:---mutations}" != --mutations ]; then
    echo 'usage: access.sh Z3 TOOLS IMAGE [--mutations]' >&2
    exit 2
fi
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-access.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$3" >"$dir/image"
cd "$dir"
bodies image
: >edits.json
if [ "$#" = 4 ]; then reader edits.json isa_checks access-edits batch adapter closure; fi
spans
reader names.json isa_checks span-result spans.json
session access_observer access observed.json batch adapter closure edits.json
# A refusal takes the place of a report.
jq -r '.[:2][] | strings' observed.json >refused
if [ -s refused ]; then cat refused >&2; exit 1; fi
solver_version
image=$(digest image)
jq -c --arg image "$image" --arg z3 "$version" --slurpfile spans spans.json \
    '[$image, $z3, $spans[0]] + .' observed.json >answers.json
reader report.json isa_checks access-report batch answers.json
jq . report.json
finished=yes
