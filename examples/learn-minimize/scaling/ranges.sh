#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
file=''
kamotsu=${KAMOTSU:-kamotsu}
usage() {
    echo "usage: $0 [--kamotsu PATH] [trial.csv[.gz] | -]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --kamotsu) shift; [ "$#" -gt 0 ] || usage 2 >&2; kamotsu=$1 ;;
        --*) usage 2 >&2 ;;
        *) [ -z "$file" ] || usage 2 >&2; file=$1 ;;
    esac
    shift
done
if [ -z "$file" ]; then file=$here/ranges/trials.csv.gz; fi
package=ranges
program=range_summary
. "$here/summary/run.sh"
