#!/bin/sh
# Compare every guard and frame edit at its byte offset. The release
# uses different symbols and indices. Duplicate trace visits are normal.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/encoder_controls"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cat > index <<'JSON'
{"symbols":[["_makoto_encode_prepared",0,512],
            ["_mk_pending_read_29_1",512,1024],["_mk_fn40",1536,64],
            ["_mk_pending_read_72_8",1600,1024],["_mk_fn61",2624,64]],
 "seen":["_mk_pending_read_72_8","_mk_fn61","_makoto_encode_prepared","_mk_fn61"]}
JSON
dd if=/dev/zero of=blank bs=2688 count=1 2>/dev/null
write_word() {
    printf '%s' "$3" | xxd -r -p | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
refuse() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    if [ "$rc" != 1 ] || [ -s out ]; then
        echo "expected ordinary refusal for $*" >&2
        exit 1
    fi
}
while read -r family i base n before after label; do
    offset=$((base+4*n))
    cp blank source
    write_word source "$offset" "$before"
    cp source want
    write_word want "$offset" "$after"
    "$bin" "$family" index source "$i" > packet
    head -1 packet > descriptor
    tail -n +2 packet > result
    cmp result want
    jq -e --arg label "$label" '.label==$label' descriptor >/dev/null
    case "$family" in
        frame-release) jq -e '.case==["medium",300,2,false,null]' descriptor >/dev/null ;;
        frame) jq -e '.case==["small",23,1,false,null]' descriptor >/dev/null ;;
    esac
    case "$family" in
        frame*) last=3; reason='mutation anchor changed' ;;
        *) last=2; reason='unexpected guard instruction' ;;
    esac
    jq -e --argjson n "$i" --argjson end "$last" '.last==($n==$end)' descriptor >/dev/null
    refuse "$family" index result "$i"
    grep -Fxq "$reason" err
done <<'EDITS'
guards 0 0 19 9f2400f1 9f2000f1 alignment 8 gets the wrong header size
guards 1 0 38 7f0202f1 7f0602f1 length 128 gets a one-byte prefix
guards 2 0 50 43050054 49050054 reject an exactly fitting empty frame
guards-release 0 0 18 9f2400f1 9f2000f1 incorrect alignment-eight header
guards-release 1 0 37 7f0202f1 7f0602f1 incorrect length-128 prefix
guards-release 2 0 49 a3070054 a9070054 reject an exactly fitting empty frame
frame 0 512 111 c8098052 e8098052 wire magic
frame 1 512 192 48008052 68008052 compact layout flag
frame 2 512 78 00008092 20008092 checksum seed
frame 3 1536 5 03010039 03050039 little-endian word destination
frame-release 0 1600 113 c8098052 e8098052 wire magic
frame-release 1 1600 81 00008092 20008092 checksum seed
frame-release 2 2624 4 036822f8 016822f8 word store data
frame-release 3 0 64 4b011932 4b011832 prefix continuation bit
EDITS
# Keep the last valid input and change the inventory around it.
for edit in '.seen+=["_mk_fn40"]' '.seen=[]' '.symbols+=.symbols[:1]' \
            '.symbols[0][2]=259' '.symbols[0][1]=2688' '.symbols=.symbols[1:]'; do
    jq "$edit" index > bad
    refuse frame-release bad source 3
done
refuse frame-release index source 4
echo 'checked fourteen encoder edits and refused changed anchors, symbols, traces and ranges'
