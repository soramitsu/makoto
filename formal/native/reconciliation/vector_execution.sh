#!/bin/sh
# Keep the measured programs as data. The host executes just the two
# selected, pinned functions in the private Unicorn machine.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo 'usage: vector_execution.sh --sdk UNICORN-SDK --image FILE --kind chain|slices'; }
invalid() { usage >&2; exit 2; }
kind='' image='' sdk=${UNICORN_SDK:-}
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; key=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    case $key in
        --image) image=$value ;;
        --kind) kind=$value ;;
        --sdk) sdk=$value ;;
        *) invalid ;;
    esac
done
test -n "$sdk" && test -n "$image" || invalid
case $kind in chain|slices) ;; *) invalid ;; esac
exec sh "$here/retail_link/run.sh" --trials "$sdk" "$image" "$kind"
