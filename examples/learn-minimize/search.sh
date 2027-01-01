#!/bin/sh
# Build the linked examples and their typed calls from this checkout.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-search.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "${1:-}" = --locked ]; then
    if [ "$#" -lt 5 ]; then
        echo 'usage: search.sh --locked DIR SOURCE_LOCK --item MODULE::FN [--guide MODULE::FN] [search options]' >&2
        exit 2
    fi
    dir=$2 lock=$3
    shift 3
    # Only select the functions to compile. Pass the full argument list
    # unchanged to the runner for its normal option and type checks.
    item= guide= previous=
    for arg do
        case $previous in
            --item) item=$arg ;;
            --guide) guide=$arg ;;
        esac
        previous=$arg
    done
    if [ -z "$item" ]; then echo 'A locked search requires --item MODULE::FN' >&2; exit 2; fi
    sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/search" search-locked \
        "$dir" "$lock" "$item" ${guide:+"$guide"}
    "$tmp/search" "$@"
    exit
fi
# Only the signed window needs the development compiler. Argument
# validation and objective selection still happen in the Makoto program.
mode=search-basic
for arg do
    if [ "$arg" = window::drift ]; then mode=search; fi
done
sh "$root/toolchain/learn/big/build.sh" "$seed" "$tmp/search" "$mode"
"$tmp/search" "$@"
