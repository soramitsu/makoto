#!/bin/sh
# Exercise six blocks and compare against the independent probe digests.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/storage_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
export LC_ALL=C
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    grep -q 'invalid storage' err
}
hash() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
"$bin" probe >corpus
dd if=corpus of=requests bs=24 count=6240 2>/dev/null
dd if=corpus of=answers bs=24 skip=6240 2>/dev/null
test "$(hash requests)" = a95f89da7cfc9107770f0570b47921392c703c7bcfc98df4e5b04edf485a2200
test "$(hash answers)" = 85d059380fe9081cef25c49c2c5553d65db6b68b10b80c4e8eed1cd05655922a
model="$here/Layout.c.in"
sed 's/while (/while  \/\* check \*\/  (/' "$model" >rts.h
test "$("$bin" inspect rts.h "$model")" = 9
for edit in 's/0xFFFFFFul/0xFFFFul/' 's/~MASK/MASK/' 's/offset = address/offset = 1/' \
            's/== mask/!= mask/' 's/current = current->next/current = NULL/' \
            's/MASK + 1/MASK + 2/' 's/next = sail_tags/next = NULL/' \
            's/(uint8_t) byte/0/' 's/return current->mem/return new_block->mem/'; do
    sed "$edit" rts.h >wrong
    reject inspect wrong "$model"
done
cat rts.h rts.h >wrong
reject inspect wrong "$model"
if [ "${STORAGE_CHECK_C:-0}" = 1 ]; then
    cat >sail.h <<'C'
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
typedef int unit;
#define UNIT 0
C
    "${CC:-cc}" -std=c11 -O0 -I. "$here/../closure_storage.c" -o probe
    ./probe <requests >measured
    cmp measured answers
fi
# Independent fixture with a populated initial image, 5,146 fresh
# rows, then 341 dependent pairs. All 27,818 observations are exact.
awk 'BEGIN {
    for (i=1; i<=2406; ++i) print i,1
}' >image
awk 'BEGIN {
    for (i=0; i<5146; ++i) {
        n=(i<1406 ? 6 : 5)
        printf "%d %d",i,n
        for (j=1; j<=n; ++j) printf " R %d 1",j+2400
        print ""
    }
    for (i=5146; i<5828; i+=2) {
        print i,"1 W 16777216 5"
        print i+1,"1 R 16777216 5"
    }
}' >valid
test "$(hash valid)" = 97d71cd1ddd9f209b10457d4d7916cc26ac76ea9a6dbbefb7286d901797a5a0d
set -- reset changed-byte wrong-block missed-write wide wrap missing-end
echo 'accepted 27818' >expected
for mode do
    "$bin" "$mode" valid >"$mode"
    echo rejected >>expected
done
cat "$@" >variants
test "$(hash variants)" = b96563c60143af68ad3df87f3c66a7854c04b24dfbeea847d2bbae712d293c32
for edit in '1s/0 6/0 5/' '1s/R/Q/' '1s/R 2401 1/R 1 256/' '1s/R 2401 1/R 1 01/' \
            's/^5146 1 W 16777216 5/5146 0/' 's/^5147 1 R/5147 1 W/' '1d'; do
    sed "$edit" valid >bad
    reject reset bad
done
echo 'Matched 6,240 requests, 62,400 answer bytes and seven memory controls.'
if [ "${STORAGE_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    for name in ConcreteRam ConcreteRamRead ConcreteRamWrite ConcreteRamBlocks ClosureStorage ClosureEffects; do
        cp "$here/../$name.lean" .
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
    lean -j1 -s131072 -DwarningAsError=true --run "$here/../ClosureRunner.lean" image valid "$@" >actual
    cmp expected actual
    echo 'Lean accepted all 27,818 events and rejected all seven edits.'
fi
