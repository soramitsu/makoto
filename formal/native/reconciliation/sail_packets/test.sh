#!/bin/sh
# Compare boot headers, controls, cumulative offsets and packet refusals.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/sail_packets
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
for f in layout plan controls stops report; do gzip -dc "$fixtures/$f.gz" >"$f"; done
"$bin" boot layout >prefixes
test "$(digest prefixes)" = 2439982ad3aa2ca8d3433afd7dabc7ae6677c114bd17352cfbcbad246d86586e
cp layout bad
printf '\002' | dd of=bad bs=1 count=1 conv=notrunc 2>/dev/null
reject 'wrong boot image' boot bad

"$bin" profile 20069980 >out
cmp out controls
"$bin" controls controls >out
cmp out report
"$bin" sweep controls >changes
test "$(digest changes)" = e33431b3fc6b08785827ba57f5b1fff796c6dd13910c4150fa7ab1ab1a875552
head -c 711 controls >bad
reject 'wrong control file size' controls bad
cp controls bad
printf x >>bad
reject 'wrong control file size' controls bad
cp controls bad
printf '\001' | dd of=bad bs=1 seek=704 conv=notrunc 2>/dev/null
reject 'wrong control observation changed have_exception' controls bad

"$bin" stops plan stops >out
cmp out stops
head -c 356 stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
cat stops >bad
tail -1 stops >>bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
awk '{line[NR]=$0} END{for(i=NR;i;i--) print line[i]}' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
sed 's/2 3 0x42/2 1 0x42/' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
sed 's/0x41/0x42/' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
cp plan bad
printf '\002' | dd of=bad bs=1 seek=32 conv=notrunc 2>/dev/null
printf '\000' | dd of=bad bs=1 seek=48 conv=notrunc 2>/dev/null
reject 'wrong cumulative checkpoint offsets' stops bad stops

observe() {
    "$bin" requests "$1" >requests
    test "$(digest requests)" = "$2"
    "$bin" check "$1" "$fixtures/$3.json" >out
    cmp out "$fixtures/$3.json"
    sed "$4" "$fixtures/$3.json" >bad
    reject 'unexpected Sail observation' check "$1" bad
}
observe basic 85eb2c7d1c1b7303f299d2c0e5eb20a9da6e4693c5a383a1f80c3a58cfe114f3 basic 's/fresh/wrong/'
observe archive da17eeb1bee7b591cbd7d0508b91361ab3a4d419af021c26282fa05ffdfc9974 archive.synthetic 's/20069980/20069979/'
observe transport a1d1482ba8f54c9cea19ac7133e24c62a1a9581b05dd1c229101678084d40759 transport.synthetic 's/false/true/'
echo 'Checked the Sail boot packet, 89 control edits, 33 checkpoints and synthetic archive and transport cases.'
