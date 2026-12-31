#!/bin/sh
# Compare the Core compiler with a seed compiler, byte for byte, and test
# the checker of Core.
#   sh check.sh SEED [OUTPUT_DIRECTORY]
# JOBS limits the parallel cases (3 by default). GENERATED is the number
# of generated programs of each kind (90 by default) and FIRST the first
# of them.
set -eu
seed=${1:?expected a seed compiler}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tests=$here/tests
jobs=${JOBS:-3} generated=${GENERATED:-90} first=${FIRST:-1}
case $seed in /*) ;; *) seed=$PWD/$seed ;; esac
if [ $# -gt 1 ]; then
    mkdir -p "$2"
    out=$(CDPATH= cd -- "$2" && pwd)
else
    out=$(mktemp -d "${TMPDIR:-/tmp}/core-check.XXXXXXXX")
    trap 'rm -rf "$out"' EXIT
fi
trap 'exit 1' HUP INT TERM
rm -rf "$out/cases"
mkdir -p "$out/cases/same" "$out/cases/refused" "$out/cases/stricter" "$out/cases/fault" "$out/cases/mutant" "$out/cases/agree"
cases=$out/cases

# The compiler goes first because it makes the shared runtime module.
nice -n 10 sh "$here/build.sh" "$seed" "$out" main
printf '%s\n' mutant fuzz generate owners | nice -n 10 xargs -P "$jobs" -n 1 sh "$here/build.sh" "$seed" "$out"

# Every construct at every type.
while read -r type most least width kinds; do
    for kind in $kinds; do
        sed "s/@T@/$type/g; s/@M@/$most/g; s/@L@/$least/g; s/@W@/$width/g" "$tests/$kind.in" > "$cases/same/$kind.$type.mkt"
    done
done <<'TYPES'
u8 255 0 8 every wide unsigned
u16 65535 0 16 every wide unsigned
u32 4294967295 0 32 every wide unsigned
u64 18446744073709551615 0 64 every wide unsigned
usize 18446744073709551615 0 64 every wide unsigned
i8 127 128 8 every signed
i16 32767 32768 16 every signed
i32 2147483647 2147483648 32 every wide signed
i64 9223372036854775807 9223372036854775808 64 every wide signed
TYPES
cp "$tests/order.mkt" "$tests/names.mkt" "$tests/suffix.mkt" "$tests"/same/*.mkt "$cases/same/"
for file in "$here"/../tests/programs/*.mkt; do
    cp "$file" "$cases/same/program.$(basename "$file")"
done

# Every operation on vectors, arrays, structs, options and enums at every
# type. Both must accept or both refuse.
sh "$tests/sweep.sh" "$tests/sweep.txt" "$cases/agree" "$cases/stricter"

# One source a line, after its name. Two spaces stand for a newline.
for kind in same refused stricter fault; do
    while IFS='|' read -r name source; do
        printf '%s\n' "$source" | sed 's/  /\
/g' > "$cases/$kind/$name.mkt"
    done < "$tests/$kind.txt"
done
while IFS='|' read -r name types source; do
    for type in $types; do
        printf '%s\n' "$source" | sed "s/@T@/$type/g" > "$cases/refused/$name.$type.mkt"
    done
done < "$tests/table.txt"

# Sizes around the limits of the seed. Both must accept or both refuse.
sh "$tests/limits.sh" "$cases/agree" 1 60 125 126 127 128 129

while IFS='|' read -r number message; do
    cp "$tests/mutated.txt" "$cases/mutant/$number.$message"
done < "$tests/mutants.txt"
i=1000
while [ "$i" -lt 1240 ]; do
    cp "$tests/mutated.txt" "$cases/mutant/$i.corrupt"
    i=$((i + 1))
done

i=$first
while [ "$i" -lt $((first + generated)) ]; do
    echo "$i" | "$out/fuzz" > "$cases/agree/generated.$i.mkt"
    echo "$i" | "$out/owners" > "$cases/agree/owners.$i.mkt"
    for level in 1 2; do
        echo "$i $level" | "$out/generate" > "$cases/agree/level$level.$i.mkt"
        { echo "$i"; cat "$cases/agree/level$level.$i.mkt"; } | "$out/fuzz" > "$cases/agree/changed$level.$i.mkt"
    done
    i=$((i + 1))
done
# The same number of corpus programs with a few tokens changed.
set -- "$cases"/same/*.mkt
i=$first
while [ "$i" -lt $((first + generated)) ]; do
    shift $((i % $#))
    { echo "$i"; cat "$1"; } | "$out/fuzz" > "$cases/agree/changed.$i.mkt"
    set -- "$cases"/same/*.mkt
    i=$((i + 1))
done

expected=0
for kind in same refused stricter fault mutant agree; do
    set -- "$cases/$kind"/*
    expected=$((expected + $#))
    printf '%s\0' "$@" | nice -n 10 xargs -0 -P "$jobs" -n 12 sh "$tests/case.sh" "$kind" "$seed" "$out"
done > "$out/log"

# The program about evaluation order also has a known output.
"$out/main" < "$tests/order.mkt" > "$out/order.c"
cc -std=c11 -o "$out/order" "$out/order.c"
status=0
"$out/order" > "$out/order.txt" || status=$?
if [ "$status" != 7 ] || ! cmp -s "$out/order.txt" "$tests/order.txt"; then
    echo "FAIL run order.mkt status $status" >> "$out/log"
fi

grep '^FAIL' "$out/log" || :
awk '$1 == "ok" { n[$2]++ } END { for (k in n) print n[k], k }' "$out/log" | sort -k 2
if grep -q '^FAIL' "$out/log" || [ "$(grep -c '^ok' "$out/log")" != "$expected" ]; then
    echo "core check failed" >&2
    exit 1
fi
echo "core check passed: $expected cases"
