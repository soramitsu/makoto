#!/bin/sh
# Live cases exercise the actual COCO adapter, solver and archive reader.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/trace/build.sh"
case "$#:${1:-}" in
    1:--offline)
        trace_build --tests
        "$driver"
        echo "Archive selection, grid comparison and probe tests passed"
        exit ;;
    1:--replay)
        trace_build
        export MAKOTO_SCALE_TRACE=$driver
        # Keep both sides of the first repeat in the order used by --changes.
        trace_file "$here/plateau/weier-b" | awk -F, '
            NR==1 {print; next}
            $1==320 && $3==1297 && $24==1 {row[$23]=$0; count++}
            END {
                if (count!=2 || !("previous" in row) || !("current" in row)) exit 1
                print row["previous"]; print row["current"]
            }' > "$tmp/pair"
        sh "$here/trace/replay.sh" plateau "$here/plateau" stalls "$tmp/pair"
        if sh "$here/trace/replay.sh" plateau "$here/plateau" plateau "$tmp/pair" 2> "$tmp/error"; then
            echo "accepted the wrong previous search" >&2
            exit 1
        fi
        grep -q '^invalid plateau proposal replay' "$tmp/error"
        sh "$here/diagnose.sh" --retraced retraced
        echo "Named replay, wrong-policy refusal and Review diagnostics passed"
        exit ;;
    0:) ;;
    *) exit 2 ;;
esac
archives=$here
if [ -d "$here/archives" ]; then archives=$here/archives; fi
trace_build
coco_compile "$here" "$tmp"
coco_solver "$here" "$tmp" live current >&2
cd "$tmp"
reject() {
    if "$driver" "$@" > rejected; then
        echo "trace accepted a changed input: $*" >&2; exit 1
    fi
}

trace_file "$archives/ninth/screen" > data
"$driver" 1 > ids
echo '10234 10466 10543 10639 10919 11242 12779 12850 13198 13659 13788 13876 13924 13950 14130 14215 14608 14893 15008 15069 15393 15571 16731 17147 17968 18196 18317 18812 18964 19074' | cmp - ids
sed -n 2p data > first
mv data table
sed '2d' table > data
reject 1
sed '2s/^10001,/10002,/' table > data
reject 1
"$driver" 4 10001 1 128 > task
./coco-record values "$tmp/live/learn.so" < task > data
"$driver" 2 10001 1 > actual
cmp first actual
printf '\000' >> data
reject 2 10001 1

"$driver" 4 385 1 269 > task
capture live task previous
cp previous current
"$driver" 3 385 269 > actual
sed -n 2p "$archives/screening.csv" | cmp - actual
# The first point starts after the header and 269 value/time pairs.
dd if=/dev/zero of=current bs=1 seek=4344 count=8 conv=notrunc 2>/dev/null
reject 3 385 269

trace_file "$archives/crossing/weier-a" |
    awk -F, 'NR==1 || ($1==320 && $3==1 && $23=="current" && $24==1)' > rows
"$driver" 5 > ./jobs
./coco-record values "$tmp/live/learn.so" < ./jobs > ./values
"$driver" 6 > stream
echo 0 > changes
"$driver" 8 > actual
trace_file "$archives/reconsider/paths" | sed -n '1,2p' | cmp - actual
mkdir cache
{
    printf '\223NUMPY\001\000\106\000'
    printf '%-69s\n' "{'descr': '<f8', 'fortran_order': False, 'shape': (1024,), }"
    cat values
} > cache/320_1.npy
"$driver" 7 | cmp stream -
printf '\000' >> cache/320_1.npy
reject 7
dd if=/dev/zero of=values bs=8 count=1 conv=notrunc 2>/dev/null
reject 6
echo 1025 > changes
reject 8
echo 'COCO screens, archive replay, cost digest and negative controls passed'
