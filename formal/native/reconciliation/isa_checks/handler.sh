#!/bin/sh
# usage: handler.sh Z3 TOOLS [IMAGE]
# Follow the assertion path of the linked image to the shared panic
# counter, replay it along the native schedule and reject nine edits.
# The report goes to standard output. Without IMAGE the instructions come
# from handler_checks. An image is checked against its published digest.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo 'usage: handler.sh Z3 TOOLS [IMAGE]' >&2
    exit 2
fi
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-handler.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 3 ]; then cat "$3" >"$dir/image"; fi
cd "$dir"
if [ "$#" = 3 ]; then bodies image; else "$tools/handler_checks" fixture >image; fi
"$tools/handler_checks" steps >steps.json
"$tools/handler_checks" requests audit >audit.json
"$tools/handler_checks" requests stack >stack.json
jq -c . audit.json stack.json | jq -cs add >edits.json
session runtime_observer assertion observed.json image steps.json edits.json
if jq -e 'type == "string"' observed.json >/dev/null; then
    jq -r . observed.json >&2
    exit 1
fi
jq -cj '.[0]' observed.json >trace.json
"$tools/handler_checks" bind image trace.json >identity

# An edit that changes the trace is refused by the native trace reader.
jq -c '.[2][]' observed.json >answers
jq -c '.[]' edits.json >edits
paste edits answers >rows
: >failures
while IFS='	' read -r edit answer; do
    case $answer in
        '['*)
            printf '%s' "$answer" >other.json
            cp image changed
            case $edit in
                '["target",'*)
                    printf '%s' "$edit" | jq -c '.[1:]' >mask.json
                    "$tools/runtime_observer" patch image mask.json >changed ;;
            esac
            if "$tools/handler_checks" bind changed other.json >accepted 2>refusal; then echo null >>failures
            else jq -Rsc 'rtrimstr("\n")' refusal >>failures
            fi ;;
        *) printf '%s\n' "$answer" >>failures ;;
    esac
done <rows
jq -cs --slurpfile seen observed.json --slurpfile audit audit.json \
    '($audit[0] | length) as $n | [$seen[0][1], .[:$n], .[$n:]]' failures >results.json
"$tools/handler_checks" report image trace.json results.json >report.json
jq -Sc . report.json
finished=yes
