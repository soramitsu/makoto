#!/bin/sh
# Validate packet conversion and archived output without a COCO installation.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cost-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
cd "$tmp"
driver=./target/debug/optimizer_overhead
"$driver" 0 > plan
[ "$(wc -l < plan)" -eq 10 ]
[ "$(head -n 1 plan)" = '320,16,11,32001611,256,0' ]
[ "$(tail -n 1 plan)" = '640,16,15,64001615,256,0' ]
# One positive unit for every observation. Both independent evaluation
# counts are 256. The expected packed word is (1024 + 1) << 48.
zero='\000\000\000\000\000\000\000\000'
calls='\000\001\000\000\000\000\000\000'
one='\000\000\000\000\000\000\360\077'
translated='\000\000\000\000\000\000\001\004'
printf '%b' "$zero$calls$calls$calls$zero" > packet
i=0
while [ "$i" -lt 256 ]; do
    printf '%b' "$one$calls" >> packet
    printf '%b' "$translated$zero" >> expected
    i=$((i+1))
done
for i in 1 2 3 4 5 6 7 8 9 10; do
    cat packet >> packets
    cat expected >> costs
done
"$driver" 1 < packets > packed
cmp costs packed
if "$driver" 1 < packet > /dev/null 2>&1; then exit 1; fi
printf 'x' >> packets
if "$driver" 1 < packets > /dev/null 2>&1; then exit 1; fi
"$driver" 2 "$here/../overhead.csv" normal 0 0 0
cmp "$here/../overhead.csv" normal
"$driver" 2 "$here/../overhead-short.csv" reverse 1 0 1
sed '1s/previous_ns,current_ns/current_ns,previous_ns/' "$here/../overhead-short.csv" | cmp - reverse
for edit in '2d' '2p' '2s/,320,/,640,/' '2s/,50,/,5,/' '2s/,[0-9]*$/,0/' '$d'; do
    sed "$edit" normal > invalid
    if "$driver" 2 invalid result 0 0 0 2>/dev/null; then exit 1; fi
    [ ! -e result ]
done
if "$driver" 2 normal result 0 3 0 2>/dev/null; then exit 1; fi
if "$driver" 2 normal normal 0 0 0 2>/dev/null; then exit 1; fi
printf '512 identical proposals\n' > check
"$driver" 3 check | cmp - check
echo 'Optimizer overhead checks passed'
