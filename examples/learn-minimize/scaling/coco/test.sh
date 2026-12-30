#!/bin/sh
# Regression checks for the COCO domain planner and foreign callback.
set -eu
case "$#:${1:-}" in 0:|1:--paired|1:--benchmark) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
. "$here/coco/build.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/coco-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${MAKOTO_SCALE_RESULTS:-}" ]; then
    "$here/build-results.sh" "$tmp"
    MAKOTO_SCALE_RESULTS=$tmp/scale_results
fi
coco_plan "$here" "$tmp" coco
plan=$tmp/coco_plan

# Split every 500 identifiers, sort and deduplicate. A small dimension
# selects bbob instead of bbob-largescale.
awk 'BEGIN {for (i=1100;i>0;i--) print "640,16," i; print "320,16,500"}' > "$tmp/data"
"$plan" 3 "$tmp/data" > "$tmp/groups"
cat > "$tmp/want" <<'END'
0 clear
0 suite 1 bbob-largescale 1-500 dimensions: 320,640 function_indices: 16
0 suite 501 bbob-largescale 501-1000 dimensions: 320,640 function_indices: 16
0 suite 1001 bbob-largescale 1001-1100 dimensions: 320,640 function_indices: 16
END
cmp "$tmp/want" "$tmp/groups"
printf '3,16,2300\n3,16,70\n3,16,70\n' > "$tmp/data"
"$plan" 3 "$tmp/data" > "$tmp/groups"
grep -qx '0 suite 70 bbob 70,2300 dimensions: 3 function_indices: 16' "$tmp/groups"

awk '$1=="ridge6" && $2=="extension640" {
    if (length($8) <= 200) exit 1
    n=split($8,ids,","); for(i=1;i<=n;i++) print "640,16," ids[i]
}' "$here/results/studies.txt" > "$tmp/data"
"$plan" 3 "$tmp/data" > "$tmp/groups"
awk '$2=="suite" {
    if (length($5)>160 || $4!="bbob-largescale") exit 1
    n=split($5,ids,","); for(i=1;i<=n;i++) print "640,16," ids[i]
}' "$tmp/groups" > "$tmp/received"
cmp "$tmp/data" "$tmp/received"

# Every repeat alternates sides, and both versions of a case stay on the
# same worker. A second batch continues ordinals without repeating warmups.
printf '20,1,11,2,0,64,2000111,64,1\n20,1,12,2,0,64,2000112,64,0\n' > "$tmp/data"
"$plan" 2 "$tmp/data" 2 2 > "$tmp/jobs"
awk '$2=="open" {if($3!=$1+3)exit 1; jobs++}
    $2==20 {if($8!=$9 || $4!=$1+10) exit 1; sides=sides $8}
    END {if(jobs!=2 || sides!="10010110") exit 1}' "$tmp/jobs"

coco_binding "$here" "$tmp" control
"$tmp/coco-control" > "$tmp/observed"
"$MAKOTO_SCALE_RESULTS" 2 5 < "$tmp/observed" > "$tmp/result"
awk -F, 'NR!=1 || $1!=5 || $2!=5 || $12!=2 || $14!=4 || $16!=5 {exit 1}
    END {if(NR!=1) exit 1}' "$tmp/result"
dd if="$tmp/observed" of="$tmp/short" bs=1 count=119 2>/dev/null
if "$MAKOTO_SCALE_RESULTS" 2 5 < "$tmp/short" >/dev/null 2>&1; then
    echo "a truncated COCO trial was accepted" >&2
    exit 1
fi
echo "COCO suites, worker order, Q48, budget and threshold checks passed"

if [ "${1:-}" = --paired ]; then
    # Exercise both workers and preserve the order of the archived pairs.
    # The regional baseline and current search both use the Makoto adapter.
    sh "$here/paired.sh" --previous "$here/regions/previous.mkt" --workers 2 \
        --dimensions 20 --functions 1 --instances 11 12 --out "$tmp/paired.csv"
    columns=1-10,12-17,19,21,23-26
    gzip -dc "$here/regions/coco.csv.gz" | \
        awk -F, 'NR==1 || ($1==20 && $2==1 && ($3==11 || $3==12))' | \
        cut -d, -f"$columns" > "$tmp/reference"
    [ "$(wc -l < "$tmp/reference")" -eq 5 ]
    cut -d, -f"$columns" "$tmp/paired.csv" | cmp - "$tmp/reference"
    sh "$here/paired.sh" --previous ridge6 --current current --legacy-previous --workers 2 \
        --dimensions 20 --functions 1 --instances 11 12 --out "$tmp/grid.csv"
    cut -d, -f"$columns" "$tmp/grid.csv" | cmp - "$tmp/reference"
    echo "Regional COCO pairs match on all non-time fields"
fi

if [ "${1:-}" = --benchmark ]; then
    # The cross-solver runner uses a different plan and result shape from pairs.
    sh "$here/benchmark.sh" --policy review --workers 2 --dimensions 20 \
        --functions 9 15 --instances 11 --out "$tmp/smoke.csv"
    awk -F, 'NR>1 { seen[$2,$5]++ }
        END { if (NR!=13) exit 1
              for (row in seen) if (seen[row]!=1) exit 1 }' "$tmp/smoke.csv"
    benchmark_rows() {
        awk -F, '$1==20 && ($2==9 || $2==15) && $3==11 && $5=="Makoto"' |
            cut -d, -f1-10,12-17,19,21 | LC_ALL=C sort
    }
    gzip -dc "$here/trials.csv.gz" | benchmark_rows > "$tmp/reference"
    [ "$(wc -l < "$tmp/reference")" -eq 2 ]
    benchmark_rows < "$tmp/smoke.csv" | cmp - "$tmp/reference"
    echo "Review matches all non-time fields in the six-solver run"
fi
