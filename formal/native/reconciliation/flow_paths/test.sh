#!/bin/sh
# A complete, generated closure with short functions, 65 internal
# callees, 89 external symbols, and a 129-bit incoming demand mask.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/flow_paths
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
jq -nr 'range(1026) | "s\(.)"' > names
jq -nc '[range(1026) | if .<872 then [2,1,0,0,1]
    elif .<937 then [1,1,0,0,1] else [0,0,0,0,1] end]' > summaries
jq -nr '"def names0 : List String := "+([range(872) | "s\(.)"]|tojson)' > exits

# Words in the header and operations are little-endian. A zero-length
# body represents a declaration supplied by another translation unit.
awk '
function word(n) { printf "%02x%02x%02x00", n%256, int(n/256)%256, int(n/65536) }
BEGIN {
    word(1026)
    for (i=0;i<1026;i++) {
        word(i<872 ? 2 : i<937 ? 1 : 0)
        word(i<937 ? 1 : 0)
        printf "000001\n"
    }
    for (i=0;i<937;i++) {
        blocks=i<886 ? 14 : 13
        ops=i<855 ? 44 : 43
        word(blocks)
        for (j=0;j<blocks;j++) {
            wide=(i==0 && j==1)
            word(0); printf "00"; word(wide ? 17 : 0); word(0); word(j==0 ? ops : 0)
            if (wide) printf "01%032d", 0
            if (j==0) {
                word(i<154 ? 876+i : 0)
                word(131072); word(65536)
                for (k=3;k<ops;k++) word(0)
            }
            printf "\n"
        }
    }
    for (i=0;i<89;i++) word(0)
}' | xxd -r -p > table
run() {
    "$reader" "$@" "$here/Batch.lean.in" "$here/SemanticsLinkRows.lean.in"
}
run table names summaries exits > got
jq -e '.[2] == {roots:872,executes:0,helpers:65,externals:89,
    blocks:13067,ops:41146,calls:154,resets:937,uses:937} and
    (.[0].SemanticsLinkRows0 | contains("340282366920938463463374607431768211456"))' got >/dev/null
# Compare every generated proof, original byte interval and body hash.
jq -cS . got > sorted
test "$(shasum -a 256 sorted | cut -d' ' -f1)" = 41b4ab7c3a754c89d0a1040cc5056136508fb2f2395b38465c6ed1e87fa408cb

refuse() {
    rc=0
    run "$@" > output 2> errors || rc=$?
    test "$rc" = 1 && test ! -s output && grep -q 'invalid return path projection' errors || exit 1
}
jq '.[0][2]=1' summaries > changed
refuse table names changed exits
sed 's/"s0"/"s1"/' exits > changed
refuse table names summaries changed
( cat table; printf x ) > changed
refuse changed names summaries exits
head -c 12000 table > changed
refuse changed names summaries exits
start=$((4+11*1026))
for patch in "4:00" "$start:00" "$((start+8)):02" "$((start+9)):ffffffff" \
             "$((start+21)):03000000" "$((start+21)):ffff0000" "$((start+21)):00000000"; do
    cp table changed
    printf '%s' "${patch#*:}" | xxd -r -p | dd of=changed bs=1 seek="${patch%:*}" conv=notrunc 2>/dev/null
    refuse changed names summaries exits
done
echo 'Return path modules, byte ranges and call counts matched.'
