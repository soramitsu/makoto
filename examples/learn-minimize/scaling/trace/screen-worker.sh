#!/bin/sh
set -eu
mode=$1 tmp=$2 driver=$3 i=$4
mkdir "$tmp/$i"
cd "$tmp/$i"
if [ "$mode" = corner ]; then
    "$driver" 4 "$i" 250 128 > ./jobs
    "$tmp/coco-record" values "$tmp/previous/learn.so" < ./jobs > data
    "$driver" 2 "$i" 250 > row
else
    for cap in 269 2048; do
        "$driver" 4 "$i" 1 "$cap" > ./jobs
        for version in previous current; do
            "$tmp/coco-record" trace "$tmp/$version/learn.so" < ./jobs > "$version"
        done
        "$driver" 3 "$i" "$cap" > row
        if [ -s row ]; then break; fi
        mv previous previous.short
        mv current current.short
    done
    [ -s row ] || exit 1
    if [ "$cap" = 2048 ] || [ "$i" = 385 ] || [ "$(( (i-482) % 50 ))" = 0 ]; then cat row; fi
fi
rm -f previous current previous.short current.short data
