#!/bin/sh
# CPU time of one signature verification for 2048, 3072 and 4096-bit keys.
#   sh cpu.sh PROGRAM [COUNT [REPETITIONS]]
# PROGRAM is the driver, for example from KEEP=PROGRAM sh compare.sh. Each
# repetition subtracts a run without verifications from a run of COUNT for
# 2048 bits, COUNT/2 for 3072 and COUNT/4 for 4096. The user and system time
# comes from time -p, in steps of 10 ms, so choose a COUNT that takes a second
# or more. CPU time does not include waiting for a core on a loaded machine.
set -eu
export LC_ALL=C
if [ "$#" -lt 1 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 PROGRAM [COUNT [REPETITIONS]]" >&2
    exit 2
fi
program=$1
count=${2:-200}
repetitions=${3:-5}
case $count$repetitions in *[!0-9]*) echo "Counts must be decimal numbers." >&2; exit 2 ;; esac
if [ "$count" -lt 4 ] || [ "$count" -gt 65535 ] || [ "$repetitions" -lt 1 ]; then
    echo "Expected 4 to 65535 verifications and at least one repetition." >&2
    exit 2
fi
if [ ! -f "$program" ] || [ ! -x "$program" ]; then
    echo "$program is not a program." >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-rsa-cpu.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# Each record is a two-byte length and a repeat operation without its count.
gzip -dc "$here/cases/timing.gz" > "$work/timing"
run() {
    # Offset and size of the record, then the count.
    tail -c "+$1" "$work/timing" | head -c "$2" > "$work/input"
    printf "\\$(printf %03o $(($3 / 256)))\\$(printf %03o $(($3 % 256)))" >> "$work/input"
    { time -p "$program" < "$work/input" > "$work/output" 2> "$work/error"; } 2> "$work/time"
    if [ "$(cat "$work/output")" != "$3" ]; then
        echo "Not every signature was accepted." >&2
        exit 1
    fi
    awk '$1 == "user" || $1 == "sys" { s += $2; n++ } END { if (n != 2) exit 1; print s }' "$work/time"
}
measure() {
    bits=$1
    n=$4
    i=0
    while [ "$i" -lt "$repetitions" ]; do
        idle=$(run "$2" "$3" 0)
        busy=$(run "$2" "$3" "$n")
        echo "$idle $busy"
        i=$((i + 1))
    done | awk -v n="$n" '{ printf "%.9f\n", 1000 * ($2 - $1) / n }' | sort -n > "$work/runs"
    awk -v bits="$bits" -v n="$n" '
        { v[NR] = $1 }
        END {
            m = NR % 2 ? v[(NR + 1) / 2] : (v[NR / 2] + v[NR / 2 + 1]) / 2
            if (m <= 0) { print bits " bits: too short to measure"; exit }
            printf "%d bits: median %.3f ms CPU per verification over %d runs of %d (min %.3f, max %.3f)\n", bits, m, NR, n, v[1], v[NR]
        }' "$work/runs"
}
measure 2048 3 554 "$count"
measure 3072 559 810 $((count / 2))
measure 4096 1371 1066 $((count / 4))
uptime | sed 's/.*load/load/'
