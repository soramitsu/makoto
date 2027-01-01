#!/bin/sh
# Benchmark the two -O2 compilers from build.sh check. Exclude input
# generation, C compilation, comparisons and reporting from the timings.
set -eu
out=${1:?expected a checked build directory}
mode=${2:-normal}
case $mode in normal|self) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
samples=$(mktemp -d "$out/samples.XXXXXXXX")
echo "Raw samples in $samples"
timing=-p
if [ "$(uname -s)" = Darwin ]; then timing=-lp; fi
measure() {
    for run in 1 2 3; do
        order='baseline compiler'
        if [ "$run" = 2 ]; then order='compiler baseline'; fi
        for tool in $order; do
            log=$samples/$1-$run-$tool
            /usr/bin/time "$timing" -o "$log.time" "$out/$tool" \
                < "$2" > "$log.c" 2> "$log.err"
            test ! -s "$log.err"
            echo "$1 $run $tool"
            grep -E '^(real|user|sys) |instructions retired' "$log.time"
        done
        cmp "$samples/$1-$run-baseline.c" "$samples/$1-$run-compiler.c"
        cmp "$samples/$1-$run-baseline.err" "$samples/$1-$run-compiler.err"
    done
}
if [ "$mode" = self ]; then
    measure self "$out/input"
    cmp "$out/baseline.c" "$samples/self-1-compiler.c"
    "$out/compiler" < "$out/variant" > "$samples/compiler.c"
    cmp "$out/compiler.c" "$samples/compiler.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$samples/compiler.c" -o "$samples/compiler"
    cmp "$out/compiler" "$samples/compiler"
    exit 0
fi

# Use the same module order as the bootstrap's integrity tool.
mkdir "$samples/src"
cp "$host/tools/integrity.mkt" "$samples/src/main.mkt"
for unit in inventory bundle digest files; do
    cp "$host/tools/$unit.mkt" "$host/tools/$unit.spec.mkt" "$samples/src/"
done
cp "$out/src/lex.mkt" "$out/src/lex.spec.mkt" "$samples/src/"
sh "$host/input.sh" "$samples/src" inventory bundle digest files lex > "$samples/integrity"
measure integrity "$samples/integrity"
measure scopes "$here/scopes.mkt"
for case_name in prefix mixed fits over; do
    printf %.1s "$case_name" | "$out/workload" > "$samples/$case_name"
    measure "$case_name" "$samples/$case_name"
done
