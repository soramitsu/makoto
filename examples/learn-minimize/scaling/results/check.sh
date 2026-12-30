#!/bin/sh
# Hand-built little-endian objective/timestamp packets, no solver install.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scale-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/build-results.sh" "$tmp"
. "$here/coco/build.sh"
coco_plan "$here" "$tmp" bench
cd "$tmp"
driver=./scale_results
# Check the six-solver plan against the published cases. The archived
# CSV sorts solvers by name, so compare the shuffled order separately.
export LC_ALL=C
./bench_plan 1 20,40,80,160,320,640 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24 11,12,13,14,15 > schedule
awk 'NR>1 {print $1,$2,$3,$4,$5}' schedule | sort > cases
gzip -dc "$here/scaled.csv.gz" | awk -F, '$5=="Makoto" {print $1,$2,$3,$4,$6}' | sort > expected
cmp expected cases
./bench_plan 1 20,640 1 11 | sed 's/ *$//' > short
diff - short <<'EXPECTED'
20 1 15 2000115 1024 2 5 1 4 0 3
640 1 11 64000111 2048 4 1 0 5 3 2
20 1 11 2000111 64 1 0 2 3 4 5
EXPECTED
if ./bench_plan 1 640 25 11 > /dev/null; then exit 1; fi
refuse() {
    if "$driver" "$@" > /dev/null 2>&1; then
        echo "unexpected success for $*" >&2
        exit 1
    fi
}
"$driver" 7 2 0 128 2 3 2 20 20 9 15 9 11 12 > plan
diff - plan <<'PLAN'
20,15,12,2,0,128,2001512,128,1
20,15,11,2,0,128,2001511,128,1
20,9,12,2,0,128,2000912,128,0
20,9,11,2,0,128,2000911,128,1
PLAN
refuse 7 1 0 128 2 1 1 10 20 1 1
refuse 7 1 0 128 1 1 1 20 0 1
refuse 7 1 0 128 1 1 1 20 24 0

# Three calls at 1/2/3 us. Starting value 8 and optimum 0. Previous
# reaches 50% at call 2, current leads at call 2, both reach 99% at 3.
zero() { printf '\000\000\000\000\000\000\000\000'; }
packet() {
    if [ "$1" = previous ]; then zero; else printf '\001\000\000\000\000\000\000\000'; fi
    printf '\003\000\000\000\000\000\000\000'
    printf '\003\000\000\000\000\000\000\000'
    printf '\240\017\000\000\000\000\000\000'
    zero
    printf '\000\000\000\000\000\000\040\100'
    printf '\350\003\000\000\000\000\000\000'
    if [ "$1" = previous ]; then
        printf '\000\000\000\000\000\000\020\100'
    else
        printf '\000\000\000\000\000\000\340\077'
    fi
    printf '\320\007\000\000\000\000\000\000'
    zero
    printf '\270\013\000\000\000\000\000\000'
}
packet previous > one
packet current > two
cat one two two one > observations
"$driver" 5 20 9 12 2 0 3 < observations > rows
diff - rows <<'ROWS'
20,9,12,2000912,Makoto,3,3,8.0,0.0,0.0,4,,,,,,2,2,3,3,3,3,previous,1,1,0
20,9,12,2000912,Makoto,3,3,8.0,0.0,0.0,4,,,,,,2,2,2,2,3,3,current,1,1,0
20,9,12,2000912,Makoto,3,3,8.0,0.0,0.0,4,,,,,,2,2,2,2,3,3,current,2,1,0
20,9,12,2000912,Makoto,3,3,8.0,0.0,0.0,4,,,,,,2,2,3,3,3,3,previous,2,1,0
ROWS
"$driver" 2 64 < one > stopped
grep -qx '64,3,8.0,0.0,0.0,4,0.0,,,,,2,2,3,3,3,3' stopped
refuse 2 2 < one
refuse 2 3 < observations
refuse 5 20 9 12 2 0 3 < one
cat one two one two > wrong
refuse 5 20 9 12 2 0 3 < wrong
# Corrupt the independent evaluation count, elapsed time or objective.
for offset in 16 49 65; do
    cp one bad
    printf '\377' | dd of=bad bs=1 seek="$offset" conv=notrunc 2>/dev/null
    refuse 2 3 < bad
done
echo "Scaling result checks passed."

# Every job of the six historical studies including the solver order.
while read -r study batch repeats scaled cap ds fs ids; do
    case $study in '#'*|'') continue ;; esac
    [ -n "$batch" ]
    "$driver" 8 "$repeats" "$scaled" "$cap" "$ds" "$fs" "$ids"
done < "$here/results/studies.txt" > studies
shasum -a 256 -c <<'HASH'
9de564cf69041dcea459782035dc6098d3a9d5e1a6a2ad58ffdd511fd9da6d69  studies
HASH
refuse 8 1 0 128 320 16 12-10
refuse 8 1 0 128 320 16 1-3,3-5
refuse 8 1 0 128 320 16 1-
