#!/bin/sh
# Tests 1 and 2 of ../../CONTRACT.md on Linux. The existing compiler, built
# natively for Linux, writes the pinned C there and answers every program of
# the check as the C build does here. The native tools compile themselves
# there to the object that they came from.
#   sh compiler.sh SEED TOOLS SYSROOT CASES WORK
# RUN is the start of a command that runs a program on Linux. JOBS limits
# the parallel runs, 3 by default.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
native=$here/../.. self=$here/../../..
seed=$1 tools=$2 sysroot=$3 cases=$4 work=$5
jobs=${JOBS:-3}
mkdir -p "$work"
# As self.sh does for macOS.
sh "$self/input.sh" "$self/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$work/input"
gzip -dc "$self/seed.c.gz" > "$work/pinned.c"
[ "$({ if command -v sha256sum > /dev/null 2>&1; then sha256sum; else shasum -a 256; fi; } < "$work/pinned.c" | sed 's/ .*//')" = "$(cat "$self/seed.sha256")" ] ||
    { echo 'seed.c.gz is not the pinned snapshot' >&2; exit 1; }
build() {
    "$tools/native-linux" < "$1" > "$2.o"
    sh "$here/../link.sh" "$sysroot" "$2.o" "$tools/runtime.o" "$2"
}
build "$work/input" "$work/compiler"
status=0
${RUN:-} "$work/compiler" < "$work/input" > "$work/written.c" 2> "$work/error" || status=$?
[ "$status" -eq 0 ] && [ ! -s "$work/error" ] && cmp "$work/written.c" "$work/pinned.c" ||
    { echo "the compiler does not write the pinned snapshot on Linux: status $status, $(head -c 300 "$work/error")"; exit 1; }
echo "the native compiler writes the pinned snapshot on Linux, $(wc -c < "$work/pinned.c" | tr -d ' ') bytes"

# The same answers, refusals included.
ls "$cases"/run/* "$cases"/refused/* "$cases"/generated/* "$cases"/taken/* | grep -v '\.input$' > "$work/list"
answers() { tr '\n' '\0' < "$work/list" | xargs -0 -P "$jobs" -n 40 sh "$here/replay.sh" "$1" | sort; }
cp "$here/replay.sh" "$work/"
answers "$seed" > "$work/want" & job=$!
# The list goes to the guest once, not a command for every group.
${RUN:-} sh -c 'tr "\n" "\0" < "$1/list" | xargs -0 -P "$2" -n 40 sh "$1/replay.sh" "$1/compiler" | sort' sh "$work" "$jobs" < /dev/null > "$work/got.raw"
wait "$job"
LC_ALL=C sort "$work/want" > "$work/want.sorted"
LC_ALL=C sort "$work/got.raw" > "$work/got.sorted"
cmp "$work/want.sorted" "$work/got.sorted" || { diff "$work/want.sorted" "$work/got.sorted" | head -4; exit 1; }
[ "$(wc -l < "$work/want.sorted")" -eq "$(wc -l < "$work/list")" ] || { echo 'answers are missing'; exit 1; }
awk '{ n[$2 != 0]++ } END { printf "it gives the same output, messages and status as the C build for %d programs and %d refusals\n", n[0], n[1] }' "$work/want.sorted"

sh "$native/build.sh" source linux > "$work/source"
build "$work/source" "$work/first"
${RUN:-} "$work/first" < "$work/source" > "$work/second.o"
cmp "$work/first.o" "$work/second.o" || { echo 'the native tools write another object for themselves on Linux'; exit 1; }
sh "$here/../link.sh" "$sysroot" "$work/second.o" "$tools/runtime.o" "$work/second"
cmp "$work/first" "$work/second" || { echo 'the two programs differ'; exit 1; }
sh "$here/../verify.sh" "$sysroot" "$work/second" "$work/first.o" "$tools/runtime.o"
echo "the native tools compile their $(wc -c < "$work/source" | tr -d ' ') bytes of source on Linux to the object of $(wc -c < "$work/first.o" | tr -d ' ') bytes that they came from"
