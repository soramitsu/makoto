#!/bin/sh
# Compare Flow programs with a reference that shares nothing with the
# backend, interpret.c. The programs are those of cases.awk and random
# ones of generate.c. Each function named case_ runs with several pairs of
# arguments, and results, output, and the class and position of faults
# have to be the same. The machine code also has to keep the registers of
# its caller, and each program has to translate to the same bytes again.
#   sh cases.sh SEED BACKEND WORK
# FIRST and LAST are the numbers of the random programs, 1 to 40 by
# default, and CASES is how many functions each of them has. PARTS are the
# parts of cases.awk to run, all by default. The seed is not used.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
backend=$2 work=$3
cc=${CC:-cc}
mkdir -p "$work"
cd "$work"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror "$here/interpret.c" -o interpret
"$cc" -std=c11 -O1 -Wall -Wextra -Werror "$here/generate.c" -o generate
"$cc" -std=c11 -O1 -Wall -Wextra -Werror -c "$here/driver.c" -o driver.o
programs=0 runs=0 faults=0 results=0

# compare NAME PAIR...
compare() {
    name=$1
    shift
    "$backend" < "$name.flow" > "$name.o" 2> "$name.log" || { echo "$name: refused: $(head -1 "$name.log")"; exit 1; }
    "$backend" < "$name.flow" | cmp -s - "$name.o" || { echo "$name: another object the second time"; exit 1; }
    "$cc" "$name.o" driver.o -o "$name.subject" 2> "$name.log" || { echo "$name: does not link"; head -5 "$name.log"; exit 1; }
    # The address of the entry point, then those of the cases.
    nm "$name.subject" | awk '
        NR == FNR { if ($1 == "func" && $3 ~ /^case_/) want[++n] = $2; next }
        $3 == "_mk_entry" { entry = $1 }
        $3 ~ /^_mk_f[0-9]+$/ { at[substr($3, 6)] = $1 }
        END { print entry; for (i = 1; i <= n; i++) print at[want[i]] }' "$name.flow" - > "$name.addresses"
    for pair do
        set -- $pair
        status=0
        ./interpret "$name.flow" "$@" > "$name.want" 2> "$name.want2" || status=$?
        # Status 3 is a program that takes too long. Its output has a start.
        [ "$status" -ne 3 ] || { echo "$name: too long for the reference"; continue; }
        [ "$status" -eq 0 ] || { echo "$name: reference: $(head -1 "$name.want2")"; exit 1; }
        "./$name.subject" "$@" < "$name.addresses" > "$name.got" 2> "$name.got2" || status=$?
        [ "$status" -eq 0 ] || { echo "$name: status $status with $pair"; exit 1; }
        cmp -s "$name.want" "$name.got" || { echo "$name: another result or output with $pair"; exit 1; }
        cmp -s "$name.want2" "$name.got2" || { echo "$name: another fault with $pair"; exit 1; }
        runs=$((runs + 1)) faults=$((faults + $(grep -c '^fault' "$name.want2" || true)))
        results=$((results + $(grep -c ' = ' "$name.want" || true)))
    done
    programs=$((programs + 1))
}

for part in ${PARTS-memory blocks calls faults}; do
    awk -v part="$part" -f "$here/cases.awk" > "$part.flow"
    compare "$part" '3 5' '9223372036854775809 18446744073709551615' '12345678901234567890 128'
done
i=${FIRST:-1}
while [ "$i" -le "${LAST:-40}" ]; do
    ./generate "$i" "${CASES:-12}" > "random_$i.flow"
    compare "random_$i" '0 0' '1234567 18446744073709551615' '5 77'
    rm "random_$i".*
    i=$((i + 1))
done
echo "$programs programs agree with the interpreter: $runs runs, $results results, $faults faults"
