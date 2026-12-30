#!/bin/sh
# Restore gzip files with one member and refuse everything else, as the
# function `restore` of the retired semantics_ir.py did.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    # The path to the library has to stay the same.
    tree=$tmp/tree/formal/native/reconciliation
    mkdir -p "$tree" "$tmp/tree/libraries"
    cp -R "$here" "$tree/"
    cp -R "$here/../../../../libraries/flate2" "$tmp/tree/libraries/"
    "${KAMOTSU:-kamotsu}" --package "$tree/gzip_member" build >&2
    reader=$tree/gzip_member/target/debug/gzip_member
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
restore() {
    rm -f content
    "$reader" "$1" "$2" content && cmp "$3" content
}
first() { [ "$1" = 0 ] || head -c "$1" "$2"; }
refused=0
refuse() {
    code=0
    refused=$((refused+1))
    rm -f content
    "$reader" "$1" "$2" content >partial 2>reason || code=$?
    test "$code" = 1 && test ! -s partial && test ! -e content && printf '%s\n' "$3" | cmp - reason
}
i=0
while [ "$i" -lt 4000 ]; do
    echo "  %$i = load i64, ptr %$((i%7)), align 8"
    i=$((i+1))
done >text
: >empty
size=$(($(wc -c <text)))
for level in 1 4 9; do
    gzip -n "-$level" -c text >packed.gz
    restore packed.gz 367001600 text
    restore packed.gz "$size" text
    refuse packed.gz $((size-1)) 'invalid IR gzip'
done
gzip -c text >named.gz
restore named.gz "$size" text
gzip -n -c empty >none.gz
restore none.gz 0 empty

length=$(($(wc -c <packed.gz)))
for cut in 0 1 9 10 17 18 $((length/2)) $((length-8)) $((length-1)); do
    first "$cut" packed.gz >short.gz
    refuse short.gz "$size" 'invalid IR gzip'
done
for more in none.gz packed.gz text; do
    cat packed.gz "$more" >long.gz
    refuse long.gz 367001600 'invalid IR gzip'
done
printf '\0' | cat packed.gz - >long.gz
refuse long.gz "$size" 'invalid IR gzip'
cat none.gz packed.gz >long.gz
refuse long.gz "$size" 'invalid IR gzip'
# Every byte of the header and of the trailer matters.
for at in 0 1 2 3 $((length-8)) $((length-5)) $((length-4)) $((length-1)); do
    { first "$at" packed.gz; printf '\377'; tail -c "+$((at+2))" packed.gz; } >changed.gz
    refuse changed.gz 367001600 'invalid IR gzip'
done
refuse text "$size" 'invalid IR gzip'
refuse missing.gz "$size" 'bad input missing.gz'
echo "Restored gzip members and refused $refused other files."
finished=yes
