#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/seed_chunks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# First payment, then the prefix through the first partial waiver.
# The expected rows and totals come from the independent schedule.
export LC_ALL=C
printf '\001' >kind
printf '\013' >flags
printf '\012\000\000\000\000\000\000\000' >fee
printf '\001\000\000\000\000\000\000\000' >units
printf '\000\000\000\000\000\000\000\000' >zero
set -- kind fee fee zero units units fee flags
initial='[81985529216486895,0,0,0,0,0,0,0]'
test "$("$bin" prefix "$@")" = "[$initial,[5349038068458057920,0,0,0,0,1,1,10]]"
refuse render "$@"
refuse prefix kind fee fee zero units units fee

# All words in this prefix fit in 16 bits. Keep the fixture in decimal.
words() {
    for value do
        printf '%b\000\000\000\000\000\000' "$(printf '\\0%03o\\0%03o' "$((value%256))" "$((value/256))")"
    done
}
printf '\001\001\001\001\001\001\000\001\001\001\001\001\001\001\001\000\000\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\001\000\001\001\001\001\001\000\001\000\001\001\001\001\001\000' >c0
words 10 20 30 0 20 0 300 30 30 0 0 10 0 10 30 500 100 20 30 20 20 20 0 20 0 0 30 30 0 30 0 10 20 20 1000 10 10 10 0 30 100 10 300 10 20 30 10 20 100 >c1
words 10 20 30 0 20 0 300 30 30 0 0 10 0 10 30 500 100 20 30 20 20 20 0 20 0 0 30 30 0 30 0 10 20 20 1000 10 10 10 0 30 100 10 300 10 20 30 10 20 66 >c2
words 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 34 >c3
words 1 2 3 3 2 1 0 3 3 3 1 1 1 1 3 0 0 2 3 2 2 2 1 2 1 3 3 3 1 3 3 1 2 2 0 1 1 1 2 3 0 1 0 1 2 3 1 2 0 >c4
cp c4 c5
words 10 20 30 0 20 0 0 30 30 0 0 10 0 10 30 0 0 20 30 20 20 20 0 20 0 0 30 30 0 30 0 10 20 20 0 10 10 10 0 30 0 10 0 10 20 30 10 20 0 >c6
printf '\013\013\013\013\013\013\004\013\013\013\013\013\013\013\013\004\004\013\013\013\013\013\013\013\013\013\013\013\013\013\013\013\013\013\004\013\013\013\013\013\004\013\004\013\013\013\013\013\004' >c7
set -- c0 c1 c2 c3 c4 c5 c6 c7
test "$("$bin" prefix "$@")" = "[$initial,[5597491758182410618,7,2400,2366,34,42,82,620]]"
for f in "$@"; do
    cp "$f" good
    printf '\377' | dd of="$f" bs=1 seek=$(($(wc -c <good)-1)) conv=notrunc 2>/dev/null
    refuse prefix "$@"
    grep -q 'different seeded column bytes' log
    mv good "$f"
done
printf '\000' >>c7
refuse prefix "$@"
echo 'Checked the seed cursor, first waiver, all eight columns and incomplete inputs'
