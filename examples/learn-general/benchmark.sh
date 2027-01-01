#!/bin/sh
# Learn all four previews. Compare the originals and the previews with
# separate formulas on every input, then time both.
# benchmark.sh [--trials EVEN] [--report FILE]
set -eu
example=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: benchmark.sh [--trials EVEN] [--report FILE]' >&2; exit 2; }
trials=40 report=''
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] && [ -n "$2" ] || usage
    case $1 in --trials) trials=$2 ;; --report) report=$2 ;; *) usage ;; esac
    shift 2
done
case $trials in *[!0-9]*|??????*|*[13579]) usage ;; esac
. "$example/fits.sh"

modules='exposure contrast meter calibration'
for name in $modules; do fit "$name" "$name" & jobs="$jobs $!"; done
# A weighted sum cannot turn around where the levels are equal.
fit contrast impossible --architecture affine & short=$!
for job in $jobs; do wait "$job" || { cat "$tmp"/*.log >&2; exit 1; }; done
status=0
wait "$short" || status=$?
if [ "$status" -ne 1 ] || [ -e "$tmp/impossible" ] || ! grep -q 'no model for output 0 stays within --max-error 0' "$tmp/impossible.log"; then
    cat "$tmp/impossible.log" >&2
    exit 1
fi

mkdir "$tmp/bench"
cp -R "$example/bench/src" "$example/bench/Kamotsu.toml" "$tmp/bench/"
for name in $modules; do
    cp "$tmp/$name/src/$name.mkt" "$example/src/$name.spec.mkt" "$tmp/bench/src/"
    echo "$name: $(outcome "$name")"
done
"$MAKOTO_TOOLS/makoto-package" source "$tmp/bench" > "$tmp/input"
"$MAKOTO_TOOLS/makoto-seed" < "$tmp/input" > "$tmp/main.c"
"${CC:-cc}" -std=c11 -O3 -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/main.c" -o "$tmp/main"
"$tmp/main" "$trials" > "$tmp/workloads"
[ "$(grep -c '"inputs":65536' "$tmp/workloads")" = 4 ]
if [ "$trials" -gt 0 ]; then
    number='\([0-9]*\.[0-9]\{1,3\}\)[0-9]*'
    sed "s/{\"name\":\"\([a-z:]*\)\".*\"exact_ns_per_item\":$number,\"learned_ns_per_item\":$number,\"median_paired_speedup\":$number.*/\1   \2 → \3 ns\/item   \4×/" "$tmp/workloads"
fi
if [ -n "$report" ]; then
    {
        printf '{"schema":"makoto-photometry/1","host":"%s","fits":[' "$(uname -srm)"
        comma=''
        for name in $modules; do printf '%s' "$comma"; tr -d '\n' < "$tmp/$name/learn.json"; comma=,; done
        printf '],"workloads":['
        paste -s -d , "$tmp/workloads" | tr -d '\n'
        printf ']}\n'
    } > "$report"
fi
echo "All previews match separate formulas on every input."
