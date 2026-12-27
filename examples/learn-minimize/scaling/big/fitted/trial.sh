#!/bin/sh
# Host operations for one independent fitted-guide experiment.
set -eu
work=$1 binary=$2 which=$3 tolerance=$4 ordinal=$5 family=$6 dim=$7 instance=$8
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
job=$work/$ordinal
driver=$work/target/debug/guide_trial
mkdir -p "$job/package/src" "$job/cache"
cd "$job"
export KAMOTSU_EVIDENCE_CACHE="$job/cache"
. "$here/prepare.sh"
learn() {
    package=$1
    shift
    "$binary" --message-format json --package "$package" learn --item model::cost "$@" \
        < /dev/null > observations 2> diagnostics
}
search() {
    name=$1 level=$2 root=$3
    shift 3
    target=$near
    if [ "$level" = 1 ]; then target=$exact; fi
    status=0
    if [ -n "$root" ]; then
        learn "$root" --minimize --probes 256 --at-most "$target" "$@" || status=$?
        if [ "$status" -gt 1 ]; then tail -c 2000 diagnostics >&2; exit 1; fi
    else
        # An unsuccessful fit has no guided search. The report still
        # includes objective calls made for the training set.
        status=2
        : > observations
    fi
    if ! run 5 "$name" "$level" "$status" >> trials.csv; then
        echo "invalid search report for $family $dim $instance $name $level" >&2
        tail -c 1500 observations >&2
        tail -c 1500 diagnostics >&2
        exit 1
    fi
}
: > learned
for level in 0 1; do
    search default "$level" "$job/package"
    search exact "$level" "$job/package" --save "$job/$level.json"
done
for size in 16 64; do
    run 4 "fitted-$size" > "$size.json"
    copy=$job/fitted-$size
    if learn "$job/package" --max-error "$limit" --inputs "$job/$size.json" --selection static --out "$copy"; then
        cp "$copy/learn.json" learned
    else
        copy=''
        : > learned
    fi
    for level in 0 1; do
        search "fitted-$size" "$level" "$copy" --guide model::cost_learned
    done
done
