#!/bin/sh
# Decompress into a private regular file. All CSV parsing, validation,
# order statistics and formatting are performed by the Makoto executable.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
scaled=0 full=1 mask=33554430 file=''
kamotsu=${KAMOTSU:-kamotsu}
usage() {
    echo "usage: $0 [--scaled] [--partial] [--kamotsu PATH] [trial.csv[.gz]] [--functions F ...]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --scaled) scaled=1 ;;
        --partial) full=0 ;;
        --kamotsu) shift; [ "$#" -gt 0 ] || usage 2 >&2; kamotsu=$1 ;;
        --functions)
            shift
            mask=0
            while [ "$#" -gt 0 ]; do
                case $1 in
                    --*) break ;;
                    [1-9]|1[0-9]|2[0-4]) mask=$((mask | (1 << $1))) ;;
                    *) usage 2 >&2 ;;
                esac
                shift
            done
            [ "$mask" -gt 0 ] || usage 2 >&2
            continue ;;
        --*) usage 2 >&2 ;;
        *) [ -z "$file" ] || usage 2 >&2; file=$1 ;;
    esac
    shift
done
if [ -z "$file" ]; then
    file=$here/trials.csv.gz
    if [ "$scaled" = 1 ]; then file=$here/scaled.csv.gz; fi
fi
package=summary
program=trial_summary
set -- "$scaled" "$full" "$mask"
. "$here/summary/run.sh"
