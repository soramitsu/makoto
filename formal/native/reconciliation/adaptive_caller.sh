#!/bin/sh
# Check each measured caller as data and optionally replay the resulting
# standalone Lean source. No input archive supplies a program to launch.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: adaptive_caller.sh STUDY [--candidate DIR_OR_IMAGE] [--mutations] [--lean-bin DIR]'
}
invalid() { usage >&2; exit 2; }
study='' candidate='' tools='' changes=0
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --mutations) changes=1; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; flag=$1 value=$2; shift 2 ;;
        -*) invalid ;;
        *) test -z "$study" || invalid; flag=study value=$1; shift ;;
    esac
    test -n "$value" || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in
        study) study=$value ;;
        --candidate) candidate=$value ;;
        --lean-bin) tools=$value ;;
        *) invalid ;;
    esac
done
test -n "$study" || invalid
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
build() {
    name=$1
    src=$here/$name
    if test "$name" = image; then src=$here/../image; fi
    mkdir "$work/$name"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    echo "$work/$name/target/debug/$name"
}
reader=${TIMED_CLOSURE:-$(build timed_closure)}
image=${MACHO_IMAGE:-$(build image)}
adapter=${BATCH_ADAPTER:-$(build batch_adapter)}
pins=$here/timed_closure/caller-links.json
collect() {
    "$reader" caller-fixture "$pins" "$1" >"$work/pin"
    "$reader" caller-file "$2" >"$work/snapshot"
    "$image" index "$work/snapshot" >"$work/index"
    "$reader" caller-select "$work/snapshot" "$work/index" >"$work/keys"
    "$image" code "$work/snapshot" "$work/keys" >"$work/functions"
    "$reader" caller-extract "$work/snapshot" "$work/functions" "$work/pin" >"$work/packet"
    "$reader" caller-bridge "$work/packet" >"$work/bridge"
    "$reader" caller-addresses "$work/packet" >"$work/addresses"
    read -r start batch <"$work/addresses"
    if test "$1" -gt 0; then printf ','; fi
    printf '['
    cat "$work/packet"
    printf ','
    "$adapter" project "$start" "$batch" "$work/bridge"
    if test "$changes" = 1 && test "$1" -ge 3; then
        printf ','
        "$adapter" controls "$start" "$batch" "$work/bridge"
    fi
    printf ']'
}
optimized=0
{
    printf '['
    collect 0 "$study/base/measure"
    collect 1 "$study/delta-current-chain/measure"
    collect 2 "$study/adaptive-run/measure"
    collect 3 "$study/adaptive-matched/chain/measure"
    collect 4 "$study/faster-chain/measure"
    if test -n "$candidate"; then
        optimized=1
        if test -d "$candidate"; then candidate=$candidate/measure; fi
        collect 5 "$candidate"
    fi
    printf ']'
} >"$work/records"
"$reader" caller-report "$work/records" "$pins" "$changes" >"$work/report"
if test -z "$tools"; then
    "$reader" caller-print "$work/report" 0
    exit 0
fi
"$reader" caller-group "$work/records" >"$work/group"
"$reader" caller-source "$work/group" "$here" >"$work/AdaptiveCaller.lean"
sh "$here/timed_closure/replay.sh" "$work/AdaptiveCaller.lean" "$tools" "$reader" "$optimized" >"$work/replay"
"$reader" caller-print "$work/report" 1 "$work/replay"
