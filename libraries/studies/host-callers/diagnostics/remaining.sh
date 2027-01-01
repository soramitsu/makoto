#!/bin/sh
# Group the open goals that check.sh --open-goals wrote by source file.
#   remaining.sh TRIALS --open-goals FILE --output FILE [--closed-tests] EXPORT...
# TRIALS is the program of ../trials.sh. The exports have the order of the TSV
# file, which must name exactly their open goals. The output is Markdown with
# links relative to its directory.
set -eu
usage() { sed -n '3s/^#   /usage: /p' "$0" >&2; exit 2; }
[ "$#" -ge 1 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
trials=$1
shift
rows='' output='' closed='' count=$#
while [ "$count" -gt 0 ]; do
    word=$1
    shift
    count=$((count - 1))
    case $word in
        --closed-tests) closed=$word ;;
        --open-goals|--output)
            [ "$count" -gt 0 ] && [ -n "$1" ] || usage
            if [ "$word" = --output ]; then output=$1; else rows=$1; fi
            shift
            count=$((count - 1)) ;;
        --*) usage ;;
        # The exports move behind the words that are still to be read.
        *) export=$(CDPATH='' cd "$word" && pwd -P); set -- "$@" "$export" ;;
    esac
done
[ -n "$rows" ] && [ -n "$output" ] && [ "$#" -gt 0 ] || usage
if [ -L "$output" ]; then echo "remaining.sh: $output is a symbolic link" >&2; exit 2; fi
directory=$(CDPATH='' cd "$(dirname "$output")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-remaining.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$trials" remaining "${here%/*}" "$rows" "$directory" ${closed:+"$closed"} "$@" > "$work/output"
cat "$work/output" > "$output"
