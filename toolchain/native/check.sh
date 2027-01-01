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
mkdir -p "$cases" "$work/references" "$work/mutants" "$work/tools"

sh "$here/build.sh" tools "$seed" "$work/tools" & tools=$!
cc -std=c11 -O1 -Wall -Werror -c "$here/tests/heap.c" -o "$work/tools/heap.o"

sh "$here/tests/collect.sh" "$seed" "$cases" "$work" "$first" "$generated"
wait "$tools"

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
