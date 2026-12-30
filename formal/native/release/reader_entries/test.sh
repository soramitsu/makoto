#!/bin/sh
# Exercise the handoff between the release reader interpreter and the
# independent return and transfer-domain checkers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/reader-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/reader_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial reader evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked reader evidence' err
}
if sh "$here/../reader_observations.sh" --core core --image image >partial 2>err; then
    exit 1
else
    [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
fi

cat >names <<'JSON'
["payload::get_span","collections::next_element","collections::next_entry",
 "collections::open_entries","collections::open_map","collections::open_sequence",
 "payload::read_bytes","payload::read_field","payload::get_tagged","payload::read_option",
 "payload::read_result","payload::read_string","payload::get_prefix","simdutf8::valid_utf8",
 "encoder::write_text","text::write"]
JSON
jq 'to_entries | map({key:.value,value:.key}) | from_entries' names >ids
jq '{fns:map(split("::")|{name:{module:.[0],name:.[1]}})}' names >core
jq '[range(length) as $i|[$i,100+4*$i,4*(15-$i),4]]' names >ranges
printf '0100000002000000030000000400000005000000060000000700000008000000' >hex
printf '090000000a0000000b0000000c0000000d0000000e0000000f00000010000000' >>hex
xxd -r -p hex >image
jq --slurpfile ids ids '{ids:$ids[0],entries:([8,9,10,12] | map(. as $i | {key:($ids[0]|to_entries|map(select(.value==$i))[0].key),value:{base:(100+4*$i),code:[16-$i]}}) | from_entries)}' names >tag-selection
for i in 0 1 2 3 4 5 6 7 8 9 10 11; do
    printf '%s' "$i" >kind
    "$entries" metadata >metadata
    jq -e ". == [$i,100+$i*4,148,152]" metadata >/dev/null
    "$entries" body >actual
    printf '%02x000000' "$((16-i))" | xxd -r -p | cmp - actual
    jq -nc --argjson i "$i" '[[[$i]],[0],[[range(19)]],[$i]]' >"plan.$i"
done
"$entries" collections | jq -e 'length == 8 and .next_entry == {axes:[2],records:[[2]]}' >/dev/null
"$entries" tags | jq -e 'length == 3 and ."payload::read_option" == [[[9]],[0],[9]]' >/dev/null
"$entries" span | jq -e '. == [[[11]],[0],[11]]' >/dev/null
"$entries" encoder | jq -e '.routines == [{base:156,code:[2],name:"write_text",target:160}]' >/dev/null
echo '[16,255,0]' >rows
"$entries" values >bytes
printf '10ff00' | xxd -r -p | cmp - bytes
"$entries" code >packed
echo '100000000f0000000e0000000d0000000c0000000b0000000a000000090000000800000007000000060000000500000004000000030000000200000001000000' | xxd -r -p | cmp - packed
"$entries" domains >domains
jq -e --slurpfile names names '
    .routines == [range(16) as $i|[$names[0][$i],100+4*$i,4+4*$i]] and
    .observed == [range(12) as $i|[$names[0][$i],range(19)]]' domains >/dev/null
echo '{"tag":7}' >tag-counts
echo '{"span":9}' >span-counts
"$entries" summary | jq -e '.[0]["collections::open_map"] == 1 and .[1].tag == 7 and
    .[2] == {span:9,"encoder::write_text":1}' >/dev/null
echo '[{"sites":[],"image_sha256":"image"},"source"]' >packet
echo '{"image_sha256":"image","sites":[]}' >previous
"$entries" manifest >current
"$entries" replay | cmp - current

changed() {
    cp "$1" original
    jq "$2" original >"$1"
    reject "$3"
    mv original "$1"
}
changed kind '.=12' metadata
changed ranges '.[0][3]=5' code
changed ranges '.[3][2]=128' domains
changed tag-selection '.entries["payload::get_prefix"].code[0]=0' tags
changed tag-selection '.entries["payload::read_result"].base+=4' tags
changed tag-selection '.ids["payload::get_tagged"]=9' tags
changed plan.1 '.[0:3]' collections
changed plan.11 '.[2][0]|=.[0:18]' domains
changed rows '.+=[256]' values
changed previous '.sites=[1]' replay
echo 'Matched twelve projections and rejected changed ranges, words, histories and replay evidence'
