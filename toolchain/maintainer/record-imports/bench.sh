#!/bin/sh
# macOS time reports retired instructions separately from CPU and elapsed time.
set -eu
export LC_ALL=C
seed=${1:?expected baseline}
out=${2:?expected development build directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tmp=$(mktemp -d "$out/bench.XXXXXXXX")
echo "Inputs, C, diagnostics and timing logs in $tmp"
OPTIMIZE=-O0 sh "$host/build-tool.sh" "$seed" "$here/workload.mkt" "$tmp/generate"
printf d | "$tmp/generate" > "$tmp/dense.input"
printf s | "$tmp/generate" > "$tmp/sparse.input"

# Use the real lexer, its tests and the shared syntax modules.
mkdir "$tmp/src"
cp "$host/base/diag.mkt" "$tmp/src/"
set -- syn_ast syn_codes syn_unicode syn_lex syn_check syn_lex_test
for name do cp "$host/syntax/$name.mkt" "$tmp/src/"; done
{
    for name in diag "$@"; do printf 'mod %s;\n' "$name"; done
    echo 'fn main() {}'
} > "$tmp/src/main.mkt"
sh "$host/input.sh" "$tmp/src" diag "$@" > "$tmp/syntax.input"

for case_name in dense sparse syntax; do
    input=$tmp/$case_name.input
    wc -c "$input"
    for pass in 1 2 3; do
        order='baseline variant'
        if [ "$pass" = 2 ]; then order='variant baseline'; fi
        for mode in $order; do
            if [ "$mode" = baseline ]; then tool=$seed; else tool=$out/compiler; fi
            log=$tmp/$case_name.$pass.$mode
            /usr/bin/time -lp -o "$log.time" "$tool" < "$input" > "$log.c" 2> "$log.err"
            test ! -s "$log.err"
            cmp "$tmp/$case_name.1.baseline.c" "$log.c"
            printf '%s %s %s\n' "$case_name" "$pass" "$mode"
            grep -E '^(real|user|sys) |instructions retired' "$log.time"
        done
    done
done
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -Werror=return-type "$tmp/syntax.1.variant.c" -o "$tmp/syntax"
"$tmp/syntax"
