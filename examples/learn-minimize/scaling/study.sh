#!/bin/bash
# Transport archived CSVs to the same Makoto reader used for fresh runs.
set -euo pipefail
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
archives=$here
if [ -d "$here/archives" ]; then archives=$here/archives; fi
usage() {
    echo "usage: $0 STUDY [DIRECTORY] [--replay PREVIOUS] [--pilot WIDE_CSV] [--changes | --reference]"
    echo "Studies in chronological order"
    sed -n '/^[a-z]/s/ .*//p' "$here/studies/cohorts.txt" | xargs
    exit "$1"
}
case ${1-} in --help|-h) usage 0;; ''|*[!a-z0-9]*) usage 2 >&2;; esac
study=$1
shift
read -r _ id known review expected < <(grep "^$study " "$here/studies/cohorts.txt") || usage 2 >&2
source_dir='' replay='' pilot='' mode=4
while [ "$#" -gt 0 ]; do
    case $1 in
        --replay) replay=${2:?missing previous solver}; shift ;;
        --pilot) [ "$id" = 1 ] || usage 2 >&2; pilot=${2:?missing pilot CSV}; shift ;;
        --reference) [ "$mode" = 4 ] && [ "$id" -ge 14 ] || usage 2 >&2; mode=3 ;;
        --changes) [ "$mode" = 4 ] || usage 2 >&2; mode=5 ;;
        --help|-h) usage 0 ;;
        -*) usage 2 >&2 ;;
        *) [ -z "$source_dir" ] || usage 2 >&2; source_dir=$1 ;;
    esac
    shift
done
source_dir=${source_dir:-$archives/$study}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$mode" = 3 ] && [ -z "${STUDY_DRIVER:-}" ]; then
    sh "$here/historical.sh" traces "$tmp/traces"
    STUDY_DRIVER=$tmp/traces
elif [ -z "${STUDY_DRIVER:-}" ]; then
    sh "$here/studies/build.sh" "$tmp/build"
    STUDY_DRIVER=$tmp/build/target/debug/study_report
fi
export STUDY_DRIVER

unpack() {
    if [ -f "$1.csv" ]; then cat "$1.csv"
    elif [ -f "$1.csv.gz" ]; then gzip -cd < "$1.csv.gz"
    else echo "missing study input $1.csv[.gz]" >&2; return 1
    fi
}
header() {
    echo d,f,instance,seed,solver,budget,calls,f0,fopt,best,duration_us,gap64,gap128,gap256,gap512,gap1024,n50,us50,n90,us90,n99,us99,version,repeat,better_prefixes,worse_prefixes
}
# The first repeat is used once per problem, regardless of execution order.
first_repeat() {
    unpack "$1" | grep -E ",$2,1,[0-9]+,[0-9]+$" |
        sort -t, -k1,1n -k2,2n -k3,3n -k23,23r
}
history() {
    local batch previous
    header
    for batch in weier-a weier-b fresh extra independent unseen; do
        first_repeat "$archives/crossing/$batch" current
    done
    for previous in reconsider range14 horizon5 trough7 bend8 ridge6; do
        if [ "$previous" = "$study" ]; then break; fi
        # A # marker starts a new generation of incumbent counts.
        printf "#"
        case $previous in
            reconsider|bend8) first_repeat "$archives/$previous/replay320" current ;;
        esac
        for batch in scaled640 fresh independent; do
            first_repeat "$archives/$previous/$batch" current
        done
        if [ "$previous" = trough7 ]; then
            first_repeat "$archives/$previous/holdout" current
            first_repeat "$archives/$previous/separate" current
        fi
    done
}
reference() {
    history > "$tmp/history"
    "$STUDY_DRIVER" 3 "$tmp/history" "$id" "$known" "$review" > "$tmp/reference"
    if [ "$(wc -l < "$tmp/reference")" -ne "$((expected+1))" ]; then
        echo "unexpected prior cohort" >&2
        return 1
    fi
    # Preserve the predecessor order and all deterministic measurements.
    local digest
    digest=$(cut -d, -f1-10,12-17,19,21,23- "$tmp/reference" | shasum -a 256 | cut -d" " -f1)
    if ! grep -Fqx "$study $digest" "$here/studies/references.txt"; then
        echo "unexpected non-time fields in $study references" >&2
        return 1
    fi
    cat "$tmp/reference"
}
if [ "$mode" = 3 ]; then reference; exit; fi

pairs() {
    local batch
    for batch in "$@"; do first_repeat "$source_dir/$batch" '(previous|current)'; done
}
cohort() {
    if [ "$id" -lt 14 ]; then
        header
        pairs weier-a weier-b
        if [ "$review" -ne "$known" ]; then pairs review; fi
        pairs fresh
        if [ "$id" -gt 1 ]; then pairs extra; fi
    else
        if [ "$mode" = 4 ]; then reference; else header; fi
        case $study in reconsider|bend8) pairs replay320;; esac
        pairs scaled640
        if [ "$mode" = 4 ]; then
            pairs fresh independent
            if [ "$study" = trough7 ]; then pairs holdout separate; fi
        fi
    fi
    if [ "$mode" = 5 ]; then
        case $study in
            sweep) pairs extension320 extension640 ;;
            ninth) pairs extension320 extension640 extension follow independent ;;
            fourlate) pairs extension320 extension640 extension previous ;;
            crossing) pairs extension320 extension640 extension previous prior ;;
        esac
        if [ "$id" -ge 14 ]; then pairs extension320 extension640; fi
    fi
}
original=$source_dir
if [ "$mode" = 4 ]; then
    digest=$(bash "$here/studies/pack.sh" "$study" "$source_dir" "$tmp/csv" "$pilot")
    key=$study
    if [ -n "$pilot" ]; then key=wide-pilot; fi
    if ! grep -Fqx "$key $digest" "$here/studies/checksums.txt"; then
        echo "$study has missing or altered non-time fields" >&2
        exit 1
    fi
    source_dir=$tmp/csv
fi
cohort > "$tmp/pairs"
"$STUDY_DRIVER" "$mode" "$tmp/pairs" "$id" "$known" "$review" "$source_dir/paths.csv"
if [ "$mode" = 4 ]; then
    . "$here/studies/reports.sh"
    if [ -n "$replay" ]; then
        "$here/study.sh" "$study" "$source_dir" --changes > "$tmp/changes"
        sh "$here/trace/replay.sh" "$study" "$original" "$replay" "$tmp/changes"
    fi
fi
