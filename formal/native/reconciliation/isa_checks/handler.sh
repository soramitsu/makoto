#!/bin/sh
# usage: handler.sh Z3 TOOLS [IMAGE [none|audit|stack]]
# Follow the assertion path of the linked image to the shared panic
# counter, replay it along the native schedule and reject edits. stack is
# the default and tries all of them, audit those of the summary. The
# report goes to standard output. Without IMAGE the instructions come from
# handler_checks. An image is checked against its published digest.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo 'usage: handler.sh Z3 TOOLS [IMAGE [none|audit|stack]]' >&2; exit 2; }
if [ "$#" -lt 2 ] || [ "$#" -gt 4 ]; then usage; fi
suite=${4:-stack}
case $suite in none|audit|stack) ;; *) usage ;; esac
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-handler.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 2 ]; then cat "$3" >"$dir/image"; fi
cd "$dir"
if [ "$#" -gt 2 ]; then bodies image; else reader image handler_checks fixture; fi
reader steps.json handler_checks steps
reader audit.json handler_checks requests audit
reader stack.json handler_checks requests stack
case $suite in
    none) echo '[]' >audit.json; echo '[]' >stack.json ;;
    audit) echo '[]' >stack.json ;;
esac
jq -cs add audit.json stack.json >edits.json
session runtime_observer assertion observed.json image steps.json edits.json
accepted observed.json
jq -cj '.[0]' observed.json >trace.json
reader identity handler_checks bind image trace.json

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
                    reader changed runtime_observer patch image mask.json ;;
            esac
            if reader accepted handler_checks bind changed other.json 2>refusal; then echo null >>failures
            else jq -Rsc 'rtrimstr("\n")' refusal >>failures
            fi ;;
        *) printf '%s\n' "$answer" >>failures ;;
    esac
done <rows
jq -cs --slurpfile seen observed.json --slurpfile audit audit.json \
    --arg suite "$suite" '($audit[0] | length) as $n | [$seen[0][1], .[:$n], .[$n:]] |
    .[:{none: 1, audit: 2, stack: 3}[$suite]]' failures >results.json
reader report.json handler_checks report image trace.json results.json
# The Python command put a space after each separator. No string has one.
jq -Sc . report.json >sorted.json
sed 's/,/, /g; s/:/: /g' sorted.json
finished=yes
