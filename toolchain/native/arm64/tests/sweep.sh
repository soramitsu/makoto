#!/bin/sh
# Check every operator at every type, exhaustively for 8-bit operands.
#   sh sweep.sh SEED BACKEND WORK
# WORK keeps the references, so that another backend can be checked later
# without building them again. ONLY is the start of the names of the
# operators to check, all by default.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 backend=$2 work=$3
cc=${CC:-cc}
if [ ! -f "$work/monitor.o" ]; then
    mkdir -p "$work"
    awk -v dir="$work" -f "$here/operators.awk"
    "$seed" < "$work/reference.mkt" > "$work/reference.c"
    grep -E '^m_[a-z0-9]+ f_[0-9]+_(wide|seed)_[a-z0-9_]+\(.*\);$' "$work/reference.c" > "$work/prototypes.h"
    # Name the C function of each reference in the row that uses it.
    awk -v wrap="$work/wrap.h" 'NR == FNR {
            name = $2; sub(/\(.*/, "", name)
            key = name; sub(/^f_[0-9]+_/, "", key); c[key] = name
            next
        }
        FNR == 1 { print "static const struct row rows[] = {" }
        {
            split("wide seed", kinds, " ")
            for (i = 1; i <= 1 + $4; i++) {
                key = kinds[i] "_" $1
                if (!(key in c)) { print "missing " key > "/dev/stderr"; exit 1 }
                if (!(key in done))
                    printf "static uint64_t %s(uint64_t a, uint64_t b) { return %s(a%s); }\n", key, c[key], ($3 == "NONE" ? "" : ", b") > wrap
                done[key] = 1
            }
            printf "{\"%s\", \"%s\", %s, %s, %s, (uint64_t)(%s), wide_%s, %s},\n", $1, $7, $2, $3, $5, $6, $1, ($4 ? "seed_" $1 : "NULL")
        }
        END { print "};" }' "$work/prototypes.h" "$work/table" > "$work/rows.h"
    cat "$work/wrap.h" "$work/rows.h" > "$work/table.h"
    "$cc" -std=c11 -O1 -w -Dmain=seed_main -Dexit=monitor_exit -Dfputs=monitor_fputs -c "$work/reference.c" -o "$work/reference.o"
    "$cc" -std=c11 -O1 -Wall -Werror -I"$work" -c "$here/monitor.c" -o "$work/monitor.o"
fi
out=$(mktemp -d "$work/run.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
trap 'exit 1' HUP INT TERM
"$backend" < "$work/sweep.flow" > "$out/sweep.o"
"$cc" "$out/sweep.o" "$work/reference.o" "$work/monitor.o" -o "$out/sweep"
nm "$out/sweep" | awk '$3 == "_mk_entry" { entry = $1 } $3 ~ /^_mk_f[0-9]+$/ { at[substr($3, 6)] = $1; n++ }
    END { print entry; for (i = 0; i < n; i++) print at[i] }' > "$out/addresses"
"$out/sweep" ${ONLY:+"$ONLY"} < "$out/addresses"
