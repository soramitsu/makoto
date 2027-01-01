#!/bin/sh
# Check the class and the source position of faults, which the ordinary
# runtime leaves out. runtime/tests/faults.c prints them.
#   sh classes.sh TOOLS
# ../linux/check.sh sets FAULTS, the runtime that prints them, LINK, the
# start of a command that links, and RUN, the start of one that runs a
# program on Linux.
# Each line of classes.txt is NAME|CLASS|TEXT|SOURCE. The program has to
# stop with the class, at the last place where TEXT occurs in SOURCE.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-classes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "${FAULTS:-}" ]; then cp "$FAULTS" "$work/faults.o"
else sh "$here/../runtime/build.sh" "$work/faults.o" "$here/../runtime/tests/faults.c"; fi
count=0 bad=0
number() {
    n=0
    for class in none bounds overflow div_zero shift unreachable variant precondition postcondition invariant termination assertion; do
        [ "$class" != "$1" ] || { echo "$n"; return; }
        n=$((n + 1))
    done
}
while IFS='|' read -r name class text source; do
    count=$((count + 1))
    printf '%s\n' "$source" > "$work/source"
    at=$(TEXT=$text awk '{ line = line $0 } END { t = ENVIRON["TEXT"]; at = -1
        for (i = 1; (k = index(substr(line, i), t)); i += k) at = i + k - 2
        print at }' "$work/source")
    [ "$at" -ge 0 ] || { echo "$name: the text is not in the source"; bad=1; continue; }
    if ! "$tools/flow" < "$work/source" > "$work/flow" 2> "$work/error" || ! "$tools/arm64" < "$work/flow" > "$work/program.o" 2> "$work/error"; then
        echo "$name: $(cat "$work/error")"; bad=1; continue
    fi
    ${LINK:-cc -o} "$work/program" "$work/program.o" "$work/faults.o"
    status=0
    ${RUN:-} "$work/program" > /dev/null 2> "$work/error" < /dev/null || status=$?
    want="fault $(number "$class") $at"
    [ "$status" -eq 101 ] && [ "$(cat "$work/error")" = "$want" ] || { echo "$name: status $status, $(cat "$work/error") instead of $want"; bad=1; }
done < "$here/classes.txt"
[ "$bad" -eq 0 ] || exit 1
echo "$count faults have the right class and position"
