#!/bin/sh
# What check.sh must accept and refuse besides the faults of its self-test.
#   sh test.sh
# common.sh describes the settings.
set -eu
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
unset WORK
expect() { # STATUS TEXT SCRIPT ARGUMENT...
    want=$1
    text=$2
    shift 2
    got=0
    sh "$@" > "$work/output" 2>&1 || got=$?
    if [ "$got" != "$want" ] || ! grep -q -e "$text" "$work/output"; then
        cat "$work/output" >&2
        echo "Status $got, expected $want and \"$text\": $*" >&2
        exit 1
    fi
}

# A program that check.sh links, the same program from outside, and one
# whose code has a fault that is not in the C.
archived sign_only
mkdir "$work/shape"
cp "$work/release.c" "$work/core.txt" "$work/shape/"
expect 0 '^  ok .* functions of the linked program' "$here/check.sh" "$work/shape"
compile "$work/release.c" -o "$work/shape/program"
expect 0 '^  ok .* functions of the linked program' "$here/check.sh" "$work/shape"
build_checker
for fault in $("$work/p256_ct" faults sign_core); do
    if "$work/p256_ct" change "$fault" "$work/core.txt" "$work/release.c" "$work/changed.c"; then break; fi
done
compile -w "$work/changed.c" -o "$work/shape/program"
expect 1 '^  FAIL .* functions of the linked program' "$here/check.sh" "$work/shape"
echo "Two linked programs were accepted and a changed one was refused."

# A library or an archive that has changed.
mkdir -p "$work/p256/src" "$work/p256/conformance"
cp -R "$here" "$work/p256/conformance/ct"
copy=$work/p256/conformance/ct
{ cat "$here/../../src/p256.mkt"; echo; } > "$work/p256/src/p256.mkt"
expect 1 'p256.mkt has changed' "$copy/check.sh" library
cp "$here/../../src/p256.mkt" "$work/p256/src/"
for name in library.core library.c; do
    gzip -dc "$here/archive/$name.gz" | sed '$d' | gzip > "$copy/archive/$name.gz"
    expect 1 "archived $name does not have the pinned digest" "$copy/check.sh" library
done
expect 2 usage "$here/check.sh"
expect 2 'no known shape' "$here/check.sh" nothing
expect 2 usage "$here/check.sh" library x
expect 2 usage "$here/residue.sh" x
echo "A changed library, two changed archives and four argument lists were refused."
