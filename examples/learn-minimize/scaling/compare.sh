#!/bin/sh
# Transport plain and gzipped trial CSVs to the native comparison package.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    cat <<'HELP'
Usage
  compare.sh [--paired FILE] [--weierstrass-serial FILE] [--weierstrass FILE]
             [--validation FILE] [--holdout FILE] [--audit FILE] [--replay-times FILE]
             [--fresh FILE] [--fresh-fixed FILE] [--short FILE] [--short-repeat FILE]
             [--sphere FILE] [--sphere-repeat FILE] [--overhead FILE]
             [--overhead-repeat FILE] [--overhead-short FILE]
             [--runtime-short FILE] [--runtime-short-repeat FILE]
             [--runtime-sphere FILE] [--runtime-sphere-repeat FILE]
  compare.sh paired-times|validation-runs|checkpoints [OPTIONS] FILE
  compare.sh short-timing [--field duration_us|stop50|us50|us90|us99] [--intervals] FILE...
  compare.sh overhead [--batch-size N] [--precision N] [--ranges] FILE...
  compare.sh median-interval RATIO...

Paired options
  --repeats N                  Require N paired replays per case (default 2)
  --scaled | --budget N        Require the scaled cap or a fixed budget
  --dimensions LIST            Comma-separated numbers or ranges such as 320,640
  --functions LIST             For example 16,19,24
  --instances LIST             For example 1-65,400
  --previous FILE --current FILE   Check costs against independent reference CSVs
HELP
    exit "$1"
}
case ${1-} in -h|--help) usage 0;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
driver=${COMPARE_DRIVER:-}
if [ -z "$driver" ]; then
    sh "$here/compare/build.sh" "$tmp/build"
    driver=$tmp/build/target/debug/trial_compare
fi

plain() {
    case $1 in
        *.gz) gzip -cd < "$1" > "$tmp/$2"; file=$tmp/$2 ;;
        *) file=$1 ;;
    esac
}

pool() {
    mode=$1
    shift
    field=0 intervals=0 batch=50 precision=3 ranges=0
    while [ "$#" -gt 0 ]; do
        case "$mode:$1" in
            1:--batch-size) batch=${2:?}; shift ;;
            1:--precision) precision=${2:?}; shift ;;
            1:--ranges) ranges=1 ;;
            2:--intervals) intervals=1 ;;
            2:--field)
                case ${2:?} in
                    duration_us) field=0;; stop50) field=1;; us50) field=2;;
                    us90) field=3;; us99) field=4;; *) usage 2 >&2;;
                esac
                shift ;;
            *:-*) usage 2 >&2 ;;
            *) break ;;
        esac
        shift
    done
    [ "$#" -gt 0 ] || usage 2 >&2
    files=$#
    i=0
    for raw in "$@"; do
        shift
        i=$((i+1))
        plain "$raw" "pool-$i"
        set -- "$@" "$file"
        if [ "$mode" = 2 ]; then set -- "$@" "${raw##*/}"; fi
    done
    if [ "$mode" = 1 ]; then
        "$driver" 1 "$batch" "$precision" "$ranges" "$files" "$@"
    else
        "$driver" 2 "$field" "$intervals" "$files" "$@"
    fi
}

paired() {
    mode=$1
    shift
    repeats=2 cap=18446744073709551615 dims=- funcs=- ids=- prev='' curr=''
    while [ "$#" -gt 1 ]; do
        case $1 in
            --repeats) repeats=$2 ;;
            --scaled)
                [ "$cap" = 18446744073709551615 ] || usage 2 >&2
                cap=0; shift; continue ;;
            --budget)
                [ "$cap" = 18446744073709551615 ] || usage 2 >&2
                case $2 in ''|0*|18446744073709551615|*[!0-9]*) usage 2 >&2 ;; esac
                cap=$2 ;;
            --dimensions) dims=$2 ;;
            --functions) funcs=$2 ;;
            --instances) ids=$2 ;;
            --previous) prev=$2 ;;
            --current) curr=$2 ;;
            *) usage 2 >&2 ;;
        esac
        shift 2
    done
    [ "$#" -eq 1 ] || usage 2 >&2
    plain "$1" pairs
    set -- "$file" "$repeats" "$cap" "$dims" "$funcs" "$ids"
    if [ -n "$prev$curr" ]; then
        [ -n "$prev" ] && [ -n "$curr" ] || usage 2 >&2
        plain "$prev" before; set -- "$@" "$file"
        plain "$curr" after; set -- "$@" "$file"
    fi
    "$driver" "$mode" "$@"
}

case ${1-} in
    short-timing) shift; pool 2 "$@" ;;
    overhead) shift; pool 1 "$@" ;;
    median-interval) shift; "$driver" 3 "$@" ;;
    paired-times) shift; paired 4 "$@" ;;
    validation-runs) shift; paired 5 "$@" ;;
    checkpoints) shift; paired 6 "$@" ;;
    *) . "$here/compare/all.sh" ;;
esac > "$tmp/report"
cat "$tmp/report"
