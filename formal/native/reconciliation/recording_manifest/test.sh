#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/recording_manifest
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

# ZIP decoding only starts after the entire archive matches its pin.
echo not-an-archive >wrong
refuse authenticate wrong
if RECORDING_MANIFEST="$bin" sh "$here/../recording_identity.sh" \
    --recordings wrong --output new >stdout 2>stderr; then exit 1; fi
grep -q 'wrong companion recording archive' stderr
test ! -e new

prefix=native-recordings/recordings/continuous/run/
{
    i=0
    while [ "$i" -lt 33 ]; do
        for leaf in out pc.bin memory.bin; do echo "$i/$leaf"; done
        i=$((i+1))
    done
    for name in bank.bin instructions.bin control.bin branches.bin opening.bin steps.log; do
        echo "$name"
    done
} >expected
{ echo outside; echo "$prefix"; sed "s|^|$prefix|" expected; } >listing
"$bin" plan listing >proposed
cmp proposed expected
sed '$d' listing >missing
refuse plan missing
for extra in 0/pc.bin 33/out 00/out unknown ../out 1/../0/pc.bin '*'; do
    { cat listing; echo "$prefix$extra"; }  >invalid-list
    refuse plan invalid-list
done
# Exercise the streamed digest of each small file. Even a complete
# inventory must fail if the instruction stream has the wrong size.
mkdir data
while IFS= read -r name; do
    case "$name" in */*) mkdir -p "data/${name%/*}" ;; esac
    echo "$name" >"data/$name"
done <expected
: >runs
refuse output data runs new
test ! -e new
if [ -n "${MAKOTO_TEST_RECORDINGS:-}" ]; then
    RECORDING_MANIFEST=$bin
    export RECORDING_MANIFEST
    sh "$here/../recording_identity.sh" --recordings "$MAKOTO_TEST_RECORDINGS" --output report
    sh "$here/../recording_identity.sh" --recordings "$MAKOTO_TEST_RECORDINGS" --verify report
fi
echo "Checked the recording archive gate, all 105 names and malformed inventories"
