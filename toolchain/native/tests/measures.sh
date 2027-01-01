#!/bin/sh
# Compare the run-time check of loop measures with the seed's, for many
# forms and types.
#   sh measures.sh SEED TOOLS WORK
# WORK keeps the seed's side, so that another lowering can be checked later
# without building it again. TUPLES is the number of cases for a function.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 tools=$2 work=$3 tuples=${TUPLES:-4000}
cc=${CC:-cc}
mkdir -p "$work"
out=$(mktemp -d "$work/run.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
trap 'exit 1' HUP INT TERM

# Three parts share the work.
part() {
    dir=$work/$1
    if [ ! -f "$dir/monitor.o" ]; then
        mkdir -p "$dir"
        awk -v dir="$dir" -v part="$1" -f "$here/measures.awk"
        "$seed" < "$dir/measures.mkt" > "$dir/seed.c"
        grep -E '^m_u8 f_[0-9]+_p[0-9]+\(.*\);$' "$dir/seed.c" > "$dir/prototypes.h"
        {
            sed -E 's/^m_u8 (f_[0-9]+_p([0-9]+))\(.*/static uint64_t s\2(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f) { return \1(a, b, c, d, e, f); }/' "$dir/prototypes.h"
            echo 'static const struct row rows[] = {'
            cat "$dir/table"
            echo '};'
        } > "$dir/table.h"
        "$cc" -std=c11 -O1 -w -Dmain=seed_main -Dexit=monitor_exit -Dfputs=monitor_fputs -c "$dir/seed.c" -o "$dir/seed.o"
        "$cc" -std=c11 -O1 -Dmain=runtime_main -Dexit=monitor_exit -Dfputs=monitor_fputs -c "$here/../runtime/runtime.c" -o "$dir/runtime.o"
        "$cc" -std=c11 -O1 -Wall -Werror -I"$dir" -c "$here/measures.c" -o "$dir/monitor.o"
    fi
    "$tools/flow" < "$dir/measures.mkt" > "$out/$1.flow"
    "$tools/arm64" < "$out/$1.flow" > "$out/$1.o"
    "$cc" "$out/$1.o" "$dir/seed.o" "$dir/runtime.o" "$dir/monitor.o" -o "$out/$1"
    nm "$out/$1" | awk '$3 == "_mk_entry" { entry = $1 } $3 ~ /^_mk_f[0-9]+$/ { at[substr($3, 6)] = $1; n++ }
        END { print entry; for (i = 0; i < n; i++) print at[i] }' > "$out/$1.at"
    "$out/$1" "$tuples" < "$out/$1.at" > "$out/$1.log"
}
part 0 & a=$!
part 1 & b=$!
part 2 & c=$!
status=0
for job in $a $b $c; do wait "$job" || status=1; done
cat "$out"/*.log | awk 'NF != 4 || /[^0-9 ]/ { print; next }
    { parts++; for (i = 1; i <= 4; i++) sum[i] += $i }
    END { printf "%d loops, %d cases, %d faults, %d failures\n", sum[1], sum[2], sum[3], sum[4]; exit parts != 3 }' || status=1
exit "$status"
