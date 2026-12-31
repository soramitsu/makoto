#!/bin/sh
# CPU and wall time of one verification and one signature of p256.
#   sh bench.sh PROGRAM [OPERATIONS [RUNS]]
# PROGRAM is the built driver of this package. Each run is a new process that
# repeats one operation on the key and signature of RFC 6979 A.2.5. The user
# and system time comes from time -p, in steps of 10 ms, so choose enough
# operations for a run of a second or more. The driver measures the wall time.
set -eu
export LC_ALL=C
if [ "$#" -lt 1 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 PROGRAM [OPERATIONS [RUNS]]" >&2
    exit 2
fi
program=$1
operations=${2:-10000}
runs=${3:-5}
case $operations$runs in *[!0-9]*) echo "Counts must be decimal numbers." >&2; exit 2 ;; esac
if [ "$operations" -lt 1 ] || [ "$operations" -gt 10000000 ] || [ "$runs" -lt 1 ]; then
    echo "Expected 1 to 10000000 operations and at least one run." >&2
    exit 2
fi
if [ ! -f "$program" ] || [ ! -x "$program" ]; then
    echo "$program is not a program." >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-p256-bench.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

secret=c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721
key=0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb67903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299
r=efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
s=f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8
# SHA-256 of "sample".
digest=af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf

# Print the CPU seconds and the wall milliseconds of one run.
measure() { # COUNT LETTER ARGUMENT...
    count=$1
    letter=$2
    shift 2
    echo "$letter $(printf %08x "$count") $*" > "$work/input"
    { time -p "$program" < "$work/input" > "$work/output"; } 2> "$work/time"
    if [ "$count" -gt 0 ]; then
        awk -v count="$count" '$2 != count { exit 1 }' "$work/output" || {
            echo "An operation failed." >&2
            exit 1
        }
    fi
    cpu=$(awk '$1 == "user" || $1 == "sys" { s += $2; n++ } END { if (n != 2) exit 1; print s }' "$work/time")
    echo "$cpu $(cut -d ' ' -f 1 "$work/output")"
}
i=0
while [ "$i" -lt "$runs" ]; do
    empty=$(measure 0 B "$key" "$digest" "$r" "$s")
    verify=$(measure "$operations" B "$key" "$digest" "$r" "$s")
    sign=$(measure "$operations" T "$secret" "$digest")
    echo "$empty $verify $sign"
    i=$((i + 1))
done > "$work/runs"
awk -v count="$operations" '
    # The median of values 1 to n, sorted in place.
    function median(v, n,    i, j, t) {
        for (i = 2; i <= n; i++)
            for (j = i; j > 1 && v[j - 1] > v[j]; j--) { t = v[j]; v[j] = v[j - 1]; v[j - 1] = t }
        return n % 2 ? v[(n + 1) / 2] : (v[n / 2] + v[n / 2 + 1]) / 2
    }
    function report(name, cpu, wall,    m) {
        m = median(cpu, NR)
        if (m <= 0) { print name ": too short to measure"; return }
        printf "%-24s median cpu %7.1f us  median wall %7.1f us  (min cpu %.1f, max cpu %.1f; %d runs x %d operations)\n",
            name, m, median(wall, NR), cpu[1], cpu[NR], NR, count
    }
    {
        verify[NR] = ($3 - $1) * 1e6 / count
        verify_wall[NR] = $4 * 1000 / count
        sign[NR] = ($5 - $1) * 1e6 / count
        sign_wall[NR] = $6 * 1000 / count
    }
    END {
        report("verify_prehashed", verify, verify_wall)
        report("sign_prehashed_rfc6979", sign, sign_wall)
    }
' "$work/runs"
uptime | sed 's/.*load/load/'
