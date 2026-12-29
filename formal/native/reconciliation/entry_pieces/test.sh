#!/bin/sh
# Read caller packets across buffered boundaries and reproduce the Lean text.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/entry_pieces
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

export LC_ALL=C
zeros() { dd if=/dev/zero bs="$1" count=1 2>/dev/null; }
patch_byte() { printf "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
zeros 5416 >boot
patch_byte boot 24 '\015'
{
    # Stack, output, pointer and header address/length pairs.
    printf '\000\360\377\017\003\000\000\000\000\020\000\000\000\000\000\000'
    printf '\240\017\000\060\003\000\000\000\140\000\000\000\000\000\000\000'
    printf '\000\000\000\040\003\000\000\000\010\000\000\000\000\000\000\000'
    printf '\000\040\000\040\003\000\000\000\300\000\000\000\000\000\000\000'
} | dd of=boot bs=1 seek=816 conv=notrunc 2>/dev/null
zeros 4976 >state
zeros 384 >pcs
zeros 136 >tailpcs
awk 'BEGIN {
    for (i=0; i<96; i++) {
        n = i < 4 ? 71 : 70
        for (j=0; j<16+n; j++) printf "%c", (j == 12 ? n : 0)
    }
}' >first
awk 'BEGIN { for (i=0; i<34*28; i++) printf "%c", (i%28 == 12 ? 12 : 0) }' >last

"$bin" buffers first >rows
test "$(digest rows)" = d7b8eae8d92799b02f988b0ed5aaa2fb9e62fb798d006654953c28dba5a27a56
"$bin" piece 0 0 boot state pcs first >entry
tail -n +2 entry >first.lean
test "$(digest first.lean)" = 75060dfc854c9e52e4db8a8c9804ad1b502ea6fcc53f20d171f4833cb2b9812c
"$bin" piece 32 20069945 boot state tailpcs last state >closing
tail -n +2 closing >last.lean
test "$(digest last.lean)" = f9e690354c8000ed7ce871b3522b45af58251445d1d3aa28777904b39684cfe9
"$bin" summary "$fixtures/observations.json" >report
test "$(digest report)" = e245d480489e06bf0e1ad61ed0eadb05fabcf4cd9e70f4705e95c3f43dd56b73
reject 'bad entry stream length' buffers last
cp first bad
patch_byte bad 13 '\041'
reject 'bad entry packet bounds' buffers bad
reject 'wrong checkpoint length' piece 0 0 boot first pcs first
cp state bad
patch_byte bad 264 '\001'
reject 'bad checkpoint flags' piece 32 20069945 boot state tailpcs last bad
cp boot bad
patch_byte bad 816 '\001'
reject 'wrong boot image' piece 0 0 bad state pcs first
sed 's/"steps":96/"steps":95/' "$fixtures/observations.json" >bad
reject 'unexpected caller coverage' summary bad
sed 's/"piece":0/"piece":1/' "$fixtures/observations.json" >bad
reject 'unexpected caller order' summary bad

# Use a sparse recording. Each empty frame has only a 16-byte header.
# The scan checks framing only. The event reader above rejects such a frame.
printf '[4,80279788,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]' >sizes
dd if=/dev/zero of=recording bs=16 count=1 seek=20069978 2>/dev/null
"$bin" slices sizes recording >slices
test "$(digest slices)" = 2ddc48cc3742cc2b5bd4bcea9d3fbead986d29db0cb420e68e01070a65a81f66
zeros 15 >bad
reject 'truncated packet stream' slices sizes bad
zeros 16 >bad
patch_byte bad 12 '\001'
reject 'packet past end of recording' slices sizes bad
echo 'Checked 96 packets, 17 caller pieces, opening and closing modules and damaged inputs.'
