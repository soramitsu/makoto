#!/bin/sh
# Exercise each discarded decision rule against its own COCO archive.
# --all also runs the large unchanged cohorts. Both modes require the
# measurement environment from scaling/requirements.txt.
set -eu
case "$#:${1:-}" in
    0:) all=0 ;;
    1:--all) all=1 ;;
    *) echo "usage: pilot-check.sh [--all]" >&2; exit 2 ;;
esac
unset PYTHONPATH MAKOTO_SCALE_TRACE
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
case ${MAKOTO_SEED:-} in ''|/*) ;; *) MAKOTO_SEED=$PWD/$MAKOTO_SEED ;; esac
. "$here/trace/build.sh"
trace_build
coco_compile "$here" "$tmp"
sh "$here/historical.sh" traces "$tmp/traces"
cd "$tmp"

# Reuse the screening comparison, including both the first changed input
# and the progress after 2048 calls. The short packet has to match the
# prefix of the long packet for each changed instance.
echo "Checking review-screening"
mkdir previous current
sh "$here/coco/solver.sh" "$seed" "$tmp/previous/learn.so" retraced
sh "$here/coco/solver.sh" "$seed" "$tmp/current/learn.so" review-screening
{
    echo 385; echo 388; echo 400; echo 416
    if [ "$all" = 1 ]; then
        seq 486 1000
    else
        printf '%s\n' 524 558 642 866 875 953
    fi
} > instances
while read -r instance; do
    sh "$here/trace/screen-worker.sh" compare "$tmp" "$driver" "$instance" > display
    grep "^$instance," "$here/screening-pilot.csv" | cmp - "$instance/row"
done < instances

reject() {
    if "$@" > output 2> error; then echo "unexpected success for $*" >&2; exit 1; else status=$?; fi
    if [ "$1" = ./traces ]; then
        [ "$status" = 1 ]
        grep -Fqx 'Invalid or missing historical measurements.' error
    else
        [ "$status" = 2 ]
        grep -Fqx 'unknown solver policy turns-unknown' error
    fi
}
reject sh "$here/coco/solver.sh" "$seed" "$tmp/unknown.so" turns-unknown
[ ! -e unknown.so ]

# Read only the current first repeat, checking each selected key occurs
# exactly once. Keep the rows byte-for-byte intact for the Makoto reader.
checked=0
check() {
    policy=$1
    archive=$2
    size=$3
    shift 3
    gzip -dc "$here/$archive.csv.gz" > archive
    awk -F, -v keys="$*" -v all="$all" -v size="$size" '
        BEGIN {
            n = split(keys, ids, " ")
            for (i = 1; i <= n; i++) wanted[ids[i]] = 1
        }
        NR == 1 { print; next }
        $23 == "current" && $24 == 1 {
            key = $1 "/" $3
            if (seen[key]++) exit 1
            count++
            if (key in wanted) found++
            if (all || key in wanted) print
        }
        END { if (count != size || !n || n != found) exit 1 }
    ' archive > rows
    case $archive in
        ninth/early|ninth/threshold|crossing/long|reconsider/broad)
            plan=9; verify=10; reject ./traces 5 ;;
        *) plan=5; verify=6; reject ./traces 9 ;;
    esac
    ./traces "$plan" > jobs
    count=$#
    if [ "$all" = 1 ]; then count=$size; fi
    [ "$(wc -l < jobs)" -eq "$count" ]
    echo "Checking $policy against $archive ($count)"
    if [ ! -f "$policy.so" ]; then
        sh "$here/coco/solver.sh" "$seed" "$tmp/$policy.so" "$policy"
    fi
    ./coco-record values "$tmp/$policy.so" < jobs > values
    # Verify initial and final costs, all five gaps and three hit calls.
    ./traces "$verify" > stream
    checked=$((checked+count))

    # Reject both a different finite cost and a nonfinite one. Also
    # check a missing final byte and trailing data on the original run.
    mv values captured
    { printf '\000\000\000\000\000\000\000\000'; tail -c +9 captured; } > values
    reject ./traces "$verify"
    { printf '\000\000\000\000\000\000\370\177'; tail -c +9 captured; } > values
    reject ./traces "$verify"
    head -c "$(($(wc -c < captured)-1))" captured > values
    reject ./traces "$verify"
    mv captured values
    printf x >> values
    reject ./traces "$verify"
}

# Include decisions the respective published policies rejected as well
# as unchanged controls, and all cases in the smallest cohorts.
check wide-unconditional wide/unconditional 42 640/523 640/513
check stalls-broad stalls/broad 91 640/582 640/574
check plateau-broad plateau/pilot320 38 320/625 320/623
check plateau-broad plateau/pilot640 33 640/648 640/632
check turns-broad turns/pilot 16 640/308 640/301
check turns-first turns/first 2 640/1493 640/1446
check turns-delayed turns/delayed 1 640/1535
check recall-broad recall/pilot 21 640/674 640/896
check rebound-broad rebound/pilot 10 640/242 640/230
check rescue-broad rescue/pilot320 8 320/1880 320/1297
check rescue-broad rescue/pilot640 6 640/242 640/1858
check rescue-cluster rescue/cluster 3 320/2013 320/1845 320/1822
check rescue-stride rescue/stride 3 640/1906 640/1858 640/230
check sweep-broad sweep/pilot320 18 320/1049 320/1018
check sweep-broad sweep/pilot640 4 640/2126 640/2111 640/1930 640/843
check twins-broad twins/broad 4 640/2277 640/2271 640/2089 640/2059
check twins-early twins/early 4 640/2277 640/2271 640/2089 640/2059
check ninth-broad ninth/broad 30 640/13950 640/13788 640/12850 640/19074
check ninth-early ninth/early 1 640/2347
check ninth-threshold ninth/threshold 1 640/2347
check fourlate-broad fourlate/broad 9 640/468 640/204
check fourlate-early fourlate/early 1 640/2457
check crossing-long crossing/long 1 640/2527
check crossing-loose crossing/loose 3 640/2554 640/572 640/472
check reconsider-broad reconsider/broad 1 640/20088
# Retry has no independent CSV. The two broad middle-gain rules agree
# here. schedule.mkt tests their distinct coarse-grid retry behavior.
check reconsider-retry reconsider/broad 1 640/20088
check trough7-pilot trough7/pilot 200 640/3056 640/3038 640/3100 320/3100
echo "Pilot screening, $checked paired runs and refusal checks passed"
