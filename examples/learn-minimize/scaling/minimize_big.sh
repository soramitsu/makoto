#!/bin/sh
# Each worker owns one trial. The Makoto plan gives this process only
# decimal arguments, an output ordinal and the requested reporting mode.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
case $seed in /*) ;; *) seed=$PWD/$seed ;; esac
build=$root/toolchain/learn/big/build.sh
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

sh "$build" "$seed" "$tmp/plan" plan
case ${1:-} in
    --help|-h) "$tmp/plan" plan --help; exit ;;
esac
"$tmp/plan" plan "$@" > "$tmp/work"
read -r jobs columns budget csv extra < "$tmp/work"
case $jobs in ''|0|*[!0-9]*) exit 2 ;; esac
case $csv in 0|1) ;; *) exit 2 ;; esac
[ -z "$extra" ] || exit 2
sed '1d' "$tmp/work" > "$tmp/tasks"
if [ -s "$tmp/tasks" ]; then
    sh "$build" "$seed" "$tmp/case" case
fi
cd "$tmp"
: > rows
: > trace
if [ -s tasks ]; then
    # Files are private to this run. Never emit a partial comparison if a
    # worker fails, including when other workers completed successfully.
    count=$(wc -l < tasks)
    workers=$(awk -v count="$count" -v n="$jobs" 'BEGIN {printf "%.0f", (n < count ? n : count)}')
    xargs -n 11 -P "$workers" sh -c '
        [ "$#" -eq 11 ] || exit 255
        id=$1
        shift
        ./case "$@" > "row.$id" || exit 255
    ' trial < tasks

    # The schedule runs widest first. Merge in original argument order
    # without putting the entire file list on a single command line.
    awk '{printf "row.%.0f\n", NR-1}' tasks > order
    xargs cat < order > combined
    awk -F, -v count="$count" '
        /^[a-z]+,/ && NF == 13 {print > "rows"; results++; next}
        {print > "trace"}
        END {if (results != count) exit 1}
    ' combined
fi

if [ "$csv" = 1 ]; then
    cat trace
    echo 'family,bits,dimensions,case,method,calls,hit_1pct,hit_1e6,hit_exact,log2_gap,depth,escaped,search_us'
    cat rows
else
    ./plan summary rows "$columns" "$budget" > table
    cat trace table
fi
