#!/bin/sh
# Write the programs of check.sh, one file each, for it and for
# ../linux/check.sh.
#   sh collect.sh SEED CASES WORK FIRST GENERATED
# CASES gets run, refused, generated and taken, the kinds of case.sh. WORK
# gets the generators. GENERATED is the number of generated programs at
# every level, and FIRST the first of them.
set -eu
[ "$#" -eq 5 ] || { sed -n '2,7s/^# *//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 cases=$2 work=$3 first=$4 generated=$5
mkdir -p "$cases/run" "$cases/refused" "$cases/generated" "$cases/taken"
for name in generate owners; do
    "$seed" < "$here/$name.mkt" > "$work/$name.c"
    cc -std=c11 -O1 -w "$work/$name.c" -o "$work/$name"
done

# Every operator at every type. The core tests add forms of the syntax.
while read -r type most least width class print value kinds; do
    sed -n "s/^[ $class]//p" "$here/values.in" |
        sed "s/@T@/$type/g; s/@M@/$most/g; s/@L@/$least/g; s/@P@/$print/g; s/@V@/$value/g" > "$cases/run/values.$type"
    for kind in $kinds; do
        sed "s/@T@/$type/g; s/@M@/$most/g; s/@L@/$least/g; s/@W@/$width/g" "$here/../core/tests/$kind.in" > "$cases/run/$kind.$type"
    done
done <<'TYPES'
u8 255 0 8 WU uint u64 every wide unsigned
u16 65535 0 16 WU uint u64 every wide unsigned
u32 4294967295 0 32 WU uint u64 every wide unsigned
u64 18446744073709551615 0 64 WU uint u64 every wide unsigned
usize 18446744073709551615 0 64 WU uint u64 every wide unsigned
i8 127 128 8 S int i64 every signed
i16 32767 32768 16 S int i64 every signed
i32 2147483647 2147483648 32 WS int i64 every wide signed
i64 9223372036854775807 9223372036854775808 64 WS int i64 every wide signed
TYPES
for name in order suffix; do cp "$here/../core/tests/$name.mkt" "$cases/run/$name"; done
for name in calls control; do cp "$here/../arm64/tests/programs/$name.mkt" "$cases/run/arm64.$name"; done
cp "$here/control.mkt" "$cases/run/control"
for file in "$here"/programs/*.mkt; do cp "$file" "$cases/run/$(basename "$file" .mkt)"; done
printf 'first line\n\000\377 second' > "$cases/run/input.input"

# One source a line, after its name. Two spaces stand for a newline.
lines() { printf '%s\n' "$1" | sed 's/  /\
/g'; }
cat "$here/faults.txt" "$here/../core/tests/fault.txt" |
    while IFS='|' read -r name source; do lines "$source" > "$cases/run/fault.$name"; done
while IFS='|' read -r name reason source; do
    { echo "$reason"; lines "$source"; } > "$cases/refused/$name"
done < "$here/refused.txt"
cp "$here/../core/tests/names.mkt" "$cases/run/names"
# The programs of the core tests, which have little to run.
for kind in same fault; do
    while IFS='|' read -r name source; do lines "$source" > "$cases/taken/$kind.$name"; done < "$here/../core/tests/$kind.txt"
done
sh "$here/../core/tests/sweep.sh" "$here/../core/tests/sweep.txt" "$cases/taken" "$cases/taken"
# The four of each number at the same time.
i=$first
while [ "$i" -lt $((first + generated)) ]; do
    jobs=
    for level in 0 1 2; do echo "$i $level" | "$work/generate" > "$cases/generated/$level.$i" & jobs="$jobs $!"; done
    echo "$i" | "$work/owners" > "$cases/generated/owners.$i" & jobs="$jobs $!"
    for job in $jobs; do wait "$job" || exit 1; done
    i=$((i + 1))
done
