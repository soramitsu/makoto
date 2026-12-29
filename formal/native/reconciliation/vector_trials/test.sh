#!/bin/sh
# Compare the complete scalar prediction streams with the original independent model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_trials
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

stream() {
    "$bin" "$1" >generated
    test "$(digest generated)" = "$2"
}
stream corpus 3f11d9571cef324b0d493a2d43d9e2c3243fbc1a3f58fe1151d4f2fe161a63d7
stream sail b66dad15daec0edda81d227a0f427a53999342c2c714bd05c68b5532dfb9a3b9
stream extended 2c098a26ceb93041e5c470cf3d0d8590f2721e9dfc15a6610be94a6335e96ea0
stream retail 868250aedd3a87373d120e31be464a1060defc8c4b06b697f7dc3c881212483d
stream requests 7cc0a43b00d8fec867e5b909f7b23c8821bac82bd8b7ac7745e56b2556fecedc
"$bin" check "$here/hardware.json" >out
cmp "$here/hardware.json" out
sed 's/2040/2041/' "$here/hardware.json" >changed
reject 'unexpected grouped instruction observation' check changed

# Test the arbitrary-input reader separately from the generated trials.
zeros() { dd if=/dev/zero of="$1" bs="$2" count=1 2>/dev/null; }
put() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
compare() {
    "$bin" reference input >out
    cmp expected out
}
zeros input 176
zeros expected 104
compare
put input 168 '\001'
put expected 4 '\007'
compare
printf x >>input
reject '' reference input

zeros input 226
for offset in 112 120 128 136 144 152 160 168; do put input "$offset" '\001'; done
put input 177 '\012'
put input 185 '\007'
put input 193 '\003'
put input 225 '\004'
zeros expected 104
put expected 0 '\001'
put expected 8 '\001'
put expected 24 '\012'
put expected 40 '\007'
put expected 56 '\003'
compare

# The first wide counter is already full. No new row may be published.
full='\377\377\377\377\377\377\377\377'
put input 16 "$full$full"
zeros expected 104
put expected 4 '\005'
put expected 16 "$full$full"
compare
# Counter overflow has priority over amount overflow.
put input 0 "$full"
put expected 4 '\004'
put expected 8 "$full"
compare
# Conservation has priority over both, including a 65-bit sum.
put input 177 '\000'
put input 185 "$full"
put input 193 '\001'
put expected 4 '\001'
compare
echo 'Checked 246 grouped batches, 12 short and 253 extended Sail trials, 17 retail ledgers and 12 instruction observations.'
