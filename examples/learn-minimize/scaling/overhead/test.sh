#!/bin/sh
# Default checks run without COCO. With --live, use the published replay
# inputs and compare all timed policy pairs before taking any measurements.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case "$#:${1:-}" in 0:|1:--live) ;; *) exit 2 ;; esac
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
case $seed in /*) ;; *) seed="$PWD/$seed" ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cost-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$root/toolchain/learn/build.sh" "$seed" "$tmp/block-tests" block-tests
"$tmp/block-tests"
sh "$root/toolchain/learn/build.sh" "$seed" "$tmp/pack" pack
cd "$tmp"
driver=./pack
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
reject() {
    if "$@" > output 2> error; then echo "unexpected success for $*" >&2; exit 1; fi
}
launcher=$here/../overhead.sh
reject sh "$launcher" --previous missing --out invalid.csv
reject sh "$launcher" --previous bend8 --current unknown --out invalid.csv
reject sh "$launcher" --previous bend8 --out invalid.csv --vary-dimensions --evict-dimensions
reject sh "$launcher" --previous bend8 --out normal
ln -s invalid.csv dangling
reject sh "$launcher" --previous bend8 --out dangling
[ ! -e invalid.csv ]
if [ "${1:-}" = --live ]; then
    sh "$launcher" --previous continuation --prepare .
    digest=$(shasum -a 256 < costs.bin)
    [ "${digest%% *}" = 7381fc4c9df9c2e38953bc41b03adfe0528304bbefe3d9b79691de921cbc9c84 ]
else
    cp packed costs.bin
fi

# The unmodified, general search gives the timing implementations a
# separate check on the duplicate table, cached keys and Q48 arithmetic.
sh "$here/build.sh" "$seed" baseline reference ridge6 0
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST baseline/right.c -o tests
./tests
check_pair() {
    for dimension in 0 1 2 3 4; do
        "$1/measure" 1 "$dimension" 1 < costs.bin > output
        [ ! -s output ]
    done
}
check_pair baseline
head -c 40959 costs.bin > invalid
reject baseline/measure 1 0 1 < invalid
cat costs.bin packet > invalid
reject baseline/measure 1 0 1 < invalid
dd if=/dev/zero of=invalid bs=40960 count=1 2>/dev/null
reject baseline/measure 1 0 1 < invalid
for bad in '2 0 1' '1 5 1' '1 0 2' '1 0' '1 0 1 extra' '1 00 1'; do
    reject baseline/measure $bad < costs.bin
done

if [ "${1:-}" = --live ]; then
    # Compile once for the whole live matrix. Select exactly the profiles
    # named by the reproduction commands through the production resolver.
    awk 'NF!=2 {exit 1} {print $1; print $2} END {if (NR!=43) exit 1}' "$here/pairs.txt" > names
    LC_ALL=C sort -u names > policies
    [ "$(wc -l < policies)" -eq 39 ]
    while read -r policy; do
        sh "$here/build.sh" profile "$policy" >> profiles
    done < policies
    awk 'BEGIN {r="    let revisions = ["; v="    let variants = ["}
        NR==FNR {if ($1=="const" && $3=="usize") {sub(/:$/, "", $2); tags[$2]=$5+0}; next}
        !($2 in tags) {exit 1}
        {r=r sep ($1+14) "usize"; v=v sep tags[$2] "usize"; sep=", "}
        END {print r "];"; print v "];"}' "$here/slot.mkt" profiles > choices
    sed '/^fn main() {}$/d' baseline/main.mkt > baseline/comparison.mkt
    sed -n '/^fn read_costs(/,/^}/p; /^fn sizes(/,/^}/p; /^fn dimension(/,/^}/p' \
        "$here/measure.mkt" >> baseline/comparison.mkt
    sed '/^    \/\/ PROFILES$/r choices
    ' "$here/compare.mkt" >> baseline/comparison.mkt
    modules=$(sed -n 's/^#file \([a-z_0-9]*\)$/\1/p' baseline/right.input | grep -v '^__std_')
    sh "$root/toolchain/maintainer/reference-input.sh" baseline/comparison.mkt matrix-src binary64 -- $modules > matrix.input
    "$seed" < matrix.input > matrix.c
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing matrix.c -o matrix
    ./matrix < costs.bin
fi
echo 'Optimizer overhead checks passed'
