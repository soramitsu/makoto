#!/bin/sh
# CPU time of seal_into and open_into per 64 KiB chunk.
#   sh cpu.sh PROGRAM [CHUNKS [REPETITIONS]]
# PROGRAM is the compiled bench package. Each repetition runs it with no
# chunks for the start-up time, then sealing only, then opening only after one
# seal. The user and system time comes from time -p, in steps of 10 ms, so
# choose enough chunks for a run of a second or more. CPU time, unlike elapsed
# time, does not include waiting for a core on a loaded machine.
set -eu
export LC_ALL=C
if [ "$#" -lt 1 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 PROGRAM [CHUNKS [REPETITIONS]]" >&2
    exit 2
fi
program=$1
chunks=${2:-1}
repetitions=${3:-5}
case $chunks$repetitions in *[!0-9]*) echo "Counts must be decimal numbers." >&2; exit 2 ;; esac
if [ "$chunks" -lt 1 ] || [ "$chunks" -gt 255 ] || [ "$repetitions" -lt 1 ]; then
    echo "Expected 1 to 255 chunks and at least one repetition." >&2
    exit 2
fi
if [ ! -f "$program" ] || [ ! -x "$program" ]; then
    echo "$program is not a program." >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aes-bench.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
measure() {
    # The three bytes are chunks, runs and mode.
    printf "\\$(printf %03o "$1")\\001\\$(printf %03o "$2")" > "$work/input"
    { time -p "$program" < "$work/input" > /dev/null 2> "$work/error"; } 2> "$work/time"
    awk '$1 == "user" || $1 == "sys" { s += $2; n++ } END { if (n != 2) exit 1; print s }' "$work/time"
}
i=0
while [ "$i" -lt "$repetitions" ]; do
    start=$(measure 0 0)
    seal=$(measure "$chunks" 1)
    open=$(measure "$chunks" 2)
    echo "$start $seal $open"
    i=$((i + 1))
done > "$work/runs"
awk -v chunks="$chunks" '
    # The median of values 1 to n, sorted in place.
    function median(v, n,    i, j, t) {
        for (i = 2; i <= n; i++)
            for (j = i; j > 1 && v[j - 1] > v[j]; j--) { t = v[j]; v[j] = v[j - 1]; v[j - 1] = t }
        return n % 2 ? v[(n + 1) / 2] : (v[n / 2] + v[n / 2 + 1]) / 2
    }
    function report(name, v, runs,    m) {
        m = median(v, NR)
        if (m <= 0) { print name ": too short to measure"; return }
        printf "%s: %.2f ms CPU per 64 KiB, %.3f MiB/s (runs:%s ms)\n", name, 1000 * m, 0.0625 / m, runs
    }
    {
        start[NR] = $1
        seal[NR] = ($2 - $1) / chunks
        open[NR] = ($3 - $1 - seal[NR]) / chunks
        seals = seals sprintf(" %.2f", 1000 * seal[NR])
        opens = opens sprintf(" %.2f", 1000 * open[NR])
    }
    END {
        report("seal_into", seal, seals)
        report("open_into", open, opens)
        printf "start-up: %.2f ms CPU (median), %d chunks per run, %d repetitions\n", 1000 * median(start, NR), chunks, NR
    }
' "$work/runs"
uptime | sed 's/.*load/load/'
