#!/bin/sh
# Synthetic ABI masks, linked transfer words, Sail packets and C trace hooks.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/memory_footprint
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
for name in open final batch kinds spans reply expected log values; do
    gzip -dc "$fixtures/$name.gz" >"$name"
done
patch() {
    printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}

test "$("$bin" observations values "$fixtures/errors.json")" = 20
sed 's/early publication/accepted/' "$fixtures/errors.json" >changed
reject 'unexpected control outcome' observations values changed
sed 's/0000020203010101/0000020201010101/' values >changed
reject 'wrong ledger or stack observation' observations changed "$fixtures/errors.json"
"$bin" plan >plan
test "$(digest plan)" = c98aceaaeda9a0457f6d07aeb2db974e86323c18e0934a0e0886263fd66e5b4a
{
    printf '['
    i=0
    while test "$i" -lt 25; do printf '"rejected",'; i=$((i+1)); done
    echo '"changed projection","changed projection","changed projection"]'
} >recorded
test "$("$bin" recorded recorded)" = 28
sed 's/changed projection/accepted/' recorded >changed
reject 'unexpected control outcome' recorded changed
reject 'missing controls' recorded "$fixtures/errors.json"

# First and last registers in each bank, including the high Q bit.
"$bin" response reply spans >out
test "$(digest out)" = 31c31d380d8d4f006c3cd5f7ddffdc21fa0cc117697841e4ba82a78b4fc7567a
head -c 805 reply >changed
reject 'wrong state packet size' response changed spans
cp reply changed
printf '!' >>changed
reject 'wrong state packet size' response changed spans
for at in 0 8; do
    cp reply changed
    patch changed "$at" '\0000'
    reject 'wrong state packet' response changed spans
done
cp reply changed
patch changed 280 '\0001'
reject 'malformed NZCV' response changed spans
cp reply changed
patch changed 805 d
reject 'changed object 2' response changed spans

: >empty
test "$("$bin" contract open empty)" = ok
test "$("$bin" contract final empty)" = ok
test "$("$bin" contract batch kinds)" = ok
reject 'wrong receipt suffix' contract batch empty
alter() {
    cp open changed
    patch changed "$1" "$2"
    reject "$3" contract changed empty
}
alter 1223 '\0001' 'access outside active stack'
alter 1592 '\0001' 'access outside active stack'
alter 4232 '\0001' 'wrong result access'
alter 4335 '\0000' 'wrong capture access'
alter 4338 '\0001' 'wrong descriptor access'
# Exchange one grouped assessment byte and a skipped suffix byte,
# preserving the total volume.
cp batch changed
patch changed 2167383 '\0000'
patch changed 2689623 '\0001'
reject 'wrong assessed_count read set' contract changed kinds

dd if=/dev/zero of=zero bs=8 count=1 2>/dev/null
printf '\340\007\100\251\340\207\100\251\340\007\100\255' >pairs
printf '\000\000\000\000\004\000\000\000\010\000\000\000' >pcs
test "$("$bin" transfers zero pairs pcs)" = '["010101010101010101010101",[64,0],80]'
head -c 11 pcs >changed
reject 'incomplete PC offset' transfers zero pairs changed
for offset in 1 12; do
    cp pcs changed
    patch changed 0 "\\0$(printf %03o "$offset")"
    reject 'wrong instruction offset' transfers zero pairs changed
done
printf '\000\150\140\374' >load
dd if=/dev/zero of=stream bs=128 count=1 2>/dev/null
cp zero segment
patch segment 0 '\0001'
test "$("$bin" transfers segment load stream)" = '["01010101",[256,0],512]'
patch segment 0 '\0003'
test "$("$bin" transfers segment load stream)" = '["01010101",[256,0],1408]'
reject 'unexpected vector byte loads' transfers zero load stream

# LDR X0, [SP]. One fetch, one data load and two table reads.
printf '\340\003\100\371' >load
head -c 4 zero >pc
test "$("$bin" compare expected load pc log)" = "$(cat "$fixtures/report.json")"
corrupt() {
    cp log changed
    patch changed "$1" "$2"
    reject "$3" compare expected load pc changed
}
corrupt 0 '\0011' 'wrong stack byte count'
corrupt 8 '\0001' 'wrong stack byte count'
corrupt 80 '\0001' 'translation or unused spans'
corrupt 208 '\0030' 'translation or unused spans'
corrupt 216 '\0001' 'translation or unused spans'
corrupt 224 '\0000' 'wrong stack byte footprint'
corrupt 238 '\0000' 'wrong image byte footprint'
reject 'memory footprint length' compare expected load pc empty
head -c 238 log >changed
reject 'memory footprint length' compare expected load pc changed
cp log changed
printf x >>changed
reject 'memory footprint length' compare expected load pc changed

# Lean adds its bundled clang to PATH. Build the trace with the host
# compiler so its builtin headers match the system C library.
if [ -z "${CC:-}" ] && command -v cc >/dev/null; then CC=cc; fi
if [ -n "${CC:-}" ] || command -v clang >/dev/null; then
    "${CC:-clang}" -std=c11 -I "$here/.." "$here/trace.c" -o record
    trace() {
        mkdir "$1-$2"
        (
            cd "$1-$2"
            rc=0
            ../record "$1" "$2" >out 2>err || rc=$?
            if test -n "$3"; then
                test "$rc" = 1
                grep -F "$3" err >/dev/null
                test ! -e memory.bin
            else
                test "$rc" = 0
                test -s memory.bin
            fi
        )
    }
    trace 2007 w ''
    trace 1020 r ''
    trace 2008 r outside
    trace 1020 w 'page table'
    trace 101f r 'page table'
    trace 3000 w 'unexpected write'
    trace 4000 w 'unexpected write'
    trace 6000 w 'unexpected write'
fi
