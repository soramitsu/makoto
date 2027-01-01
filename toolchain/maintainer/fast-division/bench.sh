#!/bin/sh
# Use the binaries from test.sh, alternating the order within each pair.
set -eu
work=${1:?expected a test result directory}
timing=-p
if [ "$(uname -s)" = Darwin ]; then timing=-lp; fi
samples=$(mktemp -d "$work/samples.XXXXXXXX")
echo "Raw timings in $samples"
measure() {
    printf '%s' "$2" > "$samples/request"
    for run in 1 2 3; do
        order='old new'
        if [ "$run" = 2 ]; then order='new old'; fi
        for version in $order; do
            log=$samples/$3-$run-$version
            /usr/bin/time "$timing" -o "$log.time" "$work/$version-$1" \
                < "$samples/request" > "$log.out" 2> "$log.err"
            test ! -s "$log.err"
            printf '%s %s %s\n' "$3" "$run" "$version"
            grep -E '^(real|user|sys) |instructions retired' "$log.time"
        done
        cmp "$samples/$3-$run-old.out" "$samples/$3-$run-new.out"
        cmp "$samples/$3-$run-old.err" "$samples/$3-$run-new.err"
    done
}
measure limbs 1 single
measure limbs 2 smaller
measure limbs 3 wide
if [ -x "$work/new-bigint" ]; then measure bigint d decimal; fi
