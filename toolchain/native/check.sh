#!/bin/sh
# Compare native programs with the same programs built from the seed's C,
# from Makoto source to standard output, standard error and exit status.
#   sh check.sh SEED [WORK]
# JOBS limits the parallel cases (3 by default). GENERATED is the number
# of generated programs at every level (60 by default) and FIRST the first
# of them. As many programs test the paths on which owned values are
# released. core/check.sh, arm64/check.sh and runtime/check.sh test the
# parts on their own, self.sh and twice.sh whole compilers.
set -eu
[ "$#" -ge 1 ] || { sed -n '2,9s/^# *//p' "$0" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
jobs=${JOBS:-3} generated=${GENERATED:-60} first=${FIRST:-1}
case $(uname -sm) in 'Darwin arm64') ;; *) echo 'This check needs an arm64 Mac.' >&2; exit 2 ;; esac
if [ "$#" -ge 2 ]; then
    mkdir -p "$2"
    work=$(CDPATH='' cd "$2" && pwd -P)
    # Executables of another version must not be used again.
    rm -rf "$work/cases" "$work/references" "$work/mutants" "$work/sweep" "$work/log"
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-native-check.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
fi
trap 'exit 1' HUP INT TERM
renice -n 10 $$ > /dev/null 2>&1 || true
cases=$work/cases
mkdir -p "$cases/run" "$cases/refused" "$cases/generated" "$cases/taken" "$work/references" "$work/mutants" "$work/tools"

sh "$here/build.sh" tools "$seed" "$work/tools" & tools=$!
cc -std=c11 -O1 -Wall -Werror -c "$here/tests/heap.c" -o "$work/tools/heap.o"
for name in generate owners; do
    "$seed" < "$here/tests/$name.mkt" > "$work/$name.c"
    cc -std=c11 -O1 -w "$work/$name.c" -o "$work/$name"
done

# Every operator at every type. The core tests add forms of the syntax.
while read -r type most least width class print value kinds; do
    sed -n "s/^[ $class]//p" "$here/tests/values.in" |
        sed "s/@T@/$type/g; s/@M@/$most/g; s/@L@/$least/g; s/@P@/$print/g; s/@V@/$value/g" > "$cases/run/values.$type"
    for kind in $kinds; do
        sed "s/@T@/$type/g; s/@M@/$most/g; s/@L@/$least/g; s/@W@/$width/g" "$here/core/tests/$kind.in" > "$cases/run/$kind.$type"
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
for name in order suffix; do cp "$here/core/tests/$name.mkt" "$cases/run/$name"; done
for name in calls control; do cp "$here/arm64/tests/programs/$name.mkt" "$cases/run/arm64.$name"; done
cp "$here/tests/control.mkt" "$cases/run/control"
for file in "$here"/tests/programs/*.mkt; do cp "$file" "$cases/run/$(basename "$file" .mkt)"; done
printf 'first line\n\000\377 second' > "$cases/run/input.input"

# One source a line, after its name. Two spaces stand for a newline.
lines() { printf '%s\n' "$1" | sed 's/  /\
/g'; }
cat "$here/tests/faults.txt" "$here/core/tests/fault.txt" |
    while IFS='|' read -r name source; do lines "$source" > "$cases/run/fault.$name"; done
while IFS='|' read -r name reason source; do
    { echo "$reason"; lines "$source"; } > "$cases/refused/$name"
done < "$here/tests/refused.txt"
cp "$here/core/tests/names.mkt" "$cases/run/names"
# The programs of the core tests, which have little to run.
for kind in same fault; do
    while IFS='|' read -r name source; do lines "$source" > "$cases/taken/$kind.$name"; done < "$here/core/tests/$kind.txt"
done
sh "$here/core/tests/sweep.sh" "$here/core/tests/sweep.txt" "$cases/taken" "$cases/taken"
wait "$tools"
i=$first
while [ "$i" -lt $((first + generated)) ]; do
    for level in 0 1 2; do echo "$i $level" | "$work/generate" > "$cases/generated/$level.$i"; done
    echo "$i" | "$work/owners" > "$cases/generated/owners.$i"
    i=$((i + 1))
done

# The check of a loop measure, apart from complete programs.
sh "$here/tests/measures.sh" "$seed" "$work/tools" "$work/sweep" > "$work/measures.log" 2>&1 & sweep=$!
expected=0
for kind in run refused generated taken; do
    set -- $(ls "$cases/$kind" | grep -v '\.input$')
    expected=$((expected + $#))
    printf "$cases/$kind/%s\\0" "$@" | xargs -0 -P "$jobs" -n 6 sh "$here/tests/case.sh" "$kind" "$seed" "$work/tools" "$work/references"
done > "$work/log"
grep '^FAIL' "$work/log" || :
awk '$1 == "ok" { n[$2]++; if ($2 == "run" || $2 == "generated") { faults += $7 == "101,"; bytes += $4; many += $8; if ($8) heaps++ } }
    /released in another order$/ { orders++ }
    $1 == "skip" { if ($2 == "taken") both++; else skipped++ }
    END { printf "%d programs agree, %d of them stop with a fault and %d allocate, %d bytes of output, %d allocations\n", n["run"] + n["generated"], faults, heaps, bytes, many
        printf "%d of them release the same blocks in another order\n", orders
        printf "%d refusals as expected, %d generated programs left out because the seed refuses them\n", n["refused"], skipped
        printf "%d programs of the core tests compile, %d are refused as there\n", n["taken"], both
        exit skipped * 20 > n["generated"] }' "$work/log"
if grep -q '^FAIL' "$work/log" || [ "$(grep -c '^ok\|^skip' "$work/log")" -ne "$expected" ]; then
    echo 'native check failed' >&2
    exit 1
fi
wait "$sweep" || { cat "$work/measures.log"; echo 'the check of loop measures failed' >&2; exit 1; }
cat "$work/measures.log"
# The seed's C and extent.mkt lay every type out alike.
sh "$here/tests/layout.sh" "$seed" "$work/tools/layout" "$cases"/run/[!i]* "$cases"/generated/2.* "$cases"/generated/owners.*
sh "$here/tests/classes.sh" "$work/tools"
sh "$here/tests/deep.sh" "$work/tools"
JOBS=$jobs sh "$here/tests/mutations.sh" "$seed" "$work"
echo "native check passed: $expected cases"
