#!/bin/sh
# runs.sh COMPILER FILE...: programs that are translated, compiled with the sanitizers, run and compared.
# "#program" begins a program in the framed form. Each "#run STATUS ARGUMENT..." after it is one run, followed by the
# standard output that is expected, its last line complete. A run that ends normally has freed every block. "#program N" says that constants
# keep N blocks until the end. Status 101 is a failed check.
# FLAGS replaces the options of the C compiler, JOBS the number of programs at a time (2).
set -eu
compiler=${1:?usage: runs.sh COMPILER FILE...}
shift
flags=${FLAGS:--O1 -fsanitize=address,undefined -fno-sanitize-recover=all}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/count.h" <<'C'
#include <stdio.h>
#include <stdlib.h>
static long live;
static void ended(void) { fprintf(stderr, "live %ld\n", live); }
__attribute__((constructor)) static void started(void) { atexit(ended); }
static void *took(void *old, void *made) { if (made && !old) ++live; return made; }
static void gave(void *p) { if (p) --live; free(p); }
#define malloc(n) took(0, malloc(n))
#define calloc(n, size) took(0, calloc(n, size))
#define realloc(p, n) took(p, realloc(p, n))
#define free(p) gave(p)
C
awk -v dir="$work" '
FNR == 1 { file = FILENAME; sub(/.*\//, "", file) }
/^#program/ {
    if (path != "") close(path)
    base = sprintf("%s/%05d", dir, ++count)
    path = base ".in"
    runs = 0
    print file ":" FNR > (base ".at")
    close(base ".at")
    print $2 + 0 > (base ".kept")
    close(base ".kept")
    next
}
/^#run / {
    close(path)
    path = sprintf("%s.%02d.out", base, ++runs)
    printf "" > path
    print substr($0, 6) > (base ".runs")
    next
}
{ print > path }' "$@"
cat > "$work/one.sh" <<'SH'
base=$1; compiler=$2; flags=$3; at=$(cat "$base.at")
"$compiler" < "$base.in" > "$base.c" 2> "$base.err" || { echo "bad $at: refused: $(cat "$base.err")"; exit 0; }
# A forced include opens libc headers before runtime_host::features can
# enable the POSIX clock declarations. Count allocations after stdlib.h.
sed '/^#include <stdlib.h>$/a\
#include "count.h"
' "$base.c" > "$base.counted.c" || exit 1
# shellcheck disable=SC2086
cc -std=c11 $flags -Werror=return-type -w "$base.counted.c" -o "$base.exe" 2> "$base.err" ||
    { echo "bad $at: the C compiler refuses it: $(head -1 "$base.err")"; exit 0; }
number=0
while read -r want arguments; do
    number=$((number + 1))
    run=$(printf '%s.%02d' "$base" "$number")
    status=0
    # shellcheck disable=SC2086
    "$base.exe" $arguments < /dev/null > "$run.got" 2> "$run.err" || status=$?
    [ -z "$(tail -c 1 "$run.got")" ] || echo >> "$run.got"
    said=$(cat "$run.err")
    message="live $(cat "$base.kept")"
    if [ "$want" = 101 ]; then said=$(head -1 "$run.err"); message='Makoto runtime check failed'; fi
    if [ "$status" != "$want" ]; then echo "bad $at run $number: status $status: $(tail -1 "$run.err")"
    elif ! cmp -s "$run.got" "$run.out"; then echo "bad $at run $number: other output: $(head -c 200 "$run.got")"
    elif [ "$said" != "$message" ]; then echo "bad $at run $number: $(tail -1 "$run.err")"
    else echo "good $at run $number"
    fi
done < "$base.runs"
rm -rf "$base.exe" "$base.c" "$base.counted.c" "$base.exe.dSYM"
SH
ls "$work"/*.in | xargs -P "${JOBS:-2}" -I '{}' sh -c 'sh "$1/one.sh" "${2%.in}" "$3" "$4"' - "$work" '{}' "$compiler" "$flags" > "$work/results"
grep '^bad' "$work/results" || :
good=$(grep -c '^good' "$work/results" || :)
wanted=$(cat "$work"/*.runs | wc -l | tr -d ' ')
echo "$good of $wanted runs as expected"
[ "$good" = "$wanted" ]
