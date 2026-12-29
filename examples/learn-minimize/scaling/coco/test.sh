#!/bin/sh
# Regression checks for the COCO domain planner and foreign callback.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/coco/build.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/coco-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
kamotsu=${KAMOTSU:-kamotsu}
if [ -z "${MAKOTO_SCALE_RESULTS:-}" ]; then
    "$here/build-results.sh" "$tmp" "$kamotsu"
    MAKOTO_SCALE_RESULTS=$tmp/scale_results
fi
cp -R "$here/coco/src" "$here/coco/Kamotsu.toml" "$tmp/"
"$kamotsu" --package "$tmp" build >&2
plan=$tmp/target/debug/coco_plan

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
