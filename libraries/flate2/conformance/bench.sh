#!/bin/sh
# Print the size and speed of flate2 and of the installed gzip on four inputs.
#   sh bench.sh
# BIN selects the Makoto tools. The speed counts processor time, which for gzip
# includes starting the program.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flate2.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$bin/makoto-package" build "$here" > "$work/driver.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/driver.c" -o "$work/driver"
gzip -dc "$here/cases/text.gz" > "$work/part"
cat "$work/part" "$work/part" "$work/part" "$work/part" > "$work/text"
head -c 4194304 /dev/urandom > "$work/random"
head -c 4194304 /dev/zero > "$work/zeros"
cp "$here/cases/fee-status.json" "$work/json"
# row INPUT METHOD BYTES OUTPUT RUNS: print one line from the times in $work/time.
row() {
    awk -v name="$1" -v how="$2" -v n="$3" -v size="$4" -v runs="$5" '
        $1 == "user" || $1 == "sys" { used += $2 }
        END {
            if (used < 0.01) used = 0.01
            printf "%-8s %-10s %8.4f %8.1f MB/s\n", name, how, size / n, n * runs / used / 1e6
        }' "$work/time"
}
echo "input    method        ratio    speed"
for name in json text random zeros; do
    n=$(wc -c < "$work/$name" | tr -d ' ')
    if [ "$name" = json ]; then runs=1000; else runs=4; fi
    for chain in 8 128; do
        { time -p "$work/driver" bench "$chain" "$runs" < "$work/$name" > "$work/record"; } 2> "$work/time"
        # The last four bytes of the record are the output size.
        size=$(od -An -v -tu1 "$work/record" | awk '
            { for (i = 1; i <= NF; i++) { byte[++count] = $i } }
            END { if (count != 24) exit 1
                  print ((byte[21] * 256 + byte[22]) * 256 + byte[23]) * 256 + byte[24] }')
        row "$name" "chain $chain" "$n" "$size" "$runs"
    done
    if [ "$name" = json ]; then runs=100; fi
    for level in 1 6; do
        { time -p sh -c 'i=$1
            while [ "$i" -gt 0 ]; do
                gzip -n "-$2" -c "$3" > "$4" || exit 1
                i=$((i - 1))
            done' sh "$runs" "$level" "$work/$name" "$work/packed"; } 2> "$work/time"
        row "$name" "gzip -$level" "$n" "$(wc -c < "$work/packed" | tr -d ' ')" "$runs"
    done
done
